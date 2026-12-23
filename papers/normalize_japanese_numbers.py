#!/usr/bin/env python3
"""Check or normalize the number notation of Japanese mathematical manuscripts.

Only Japanese count expressions and the listed conventional terms are handled.
Use the read-only default first, and review a diff after applying --write.
"""
import argparse
from pathlib import Path
import re

DIGITS = dict(zip("〇一二三四五六七八九", range(10)))
UNITS = {"十": 10, "百": 100, "千": 1000}
NUM = r"[〇一二三四五六七八九十百千]+"

# Conventional mathematical vocabulary and idioms, including words whose
# last character could otherwise look like the beginning of a count.
FIXED = (
    "一対一", "一つ一つ", "一人一人", "一度に", "一度も", "もう一度",
    "一種の", "一部", "一般", "一意", "一様", "一巡", "一直線上",
    "同一", "唯一", "単一", "統一", "均一",
    "三角形", "四角形", "二角形", "三角関数", "三角不等式",
    "三角群", "三角方程式", "三角関係式", "三角比",
    "三角モーメント", "三角多項式",
    "二等分線", "二等辺", "二面体", "四面体", "六面体",
    "八面体", "十二面体", "二十面体", "五芒星",
    "二項係数", "二項定理", "二項分布", "二項変換", "四元数",
    "一次式", "一次形式", "一次方程式", "一次関数", "一次合同式",
    "一次独立", "一次従属", "一次不等式", "一次多項式",
    "二次式", "二次形式", "二次方程式", "二次関数", "二次多項式",
    "二次体", "二次部分体", "二次指標", "三次体", "三次部分体",
    "四次体", "四次部分体", "二次拡大", "三次拡大", "四次拡大",
    "二次曲線", "二次曲面",
    "二重被覆", "二重計数", "二重多面体", "二重正二十面体",
    "二部グラフ", "二値関数", "二値変数", "三叉",
)

ARABIC_TERMS = {
    "1次式": "一次式", "1次不等式": "一次不等式",
    "1次方程式": "一次方程式", "1次形式": "一次形式",
    "1次独立": "一次独立", "1次従属": "一次従属",
    "2次式": "二次式", "2次形式": "二次形式", "2次体": "二次体",
    "2次指標": "二次指標", "2乗半径": "二乗半径", "2乗和": "二乗和",
    "2等分線": "二等分線", "2等辺": "二等辺", "2項係数": "二項係数",
    "2重被覆": "二重被覆", "2重計数": "二重計数",
    "3角形": "三角形", "4角形": "四角形", "3角関数": "三角関数",
    "4元数": "四元数", "2面体": "二面体", "4面体": "四面体",
    "6面体": "六面体", "8面体": "八面体", "12面体": "十二面体",
    "20面体": "二十面体",
}
ARABIC_TERM_PATTERN = re.compile(
    r"(?<![0-9])(?:"
    + "|".join(map(re.escape, sorted(ARABIC_TERMS, key=lambda x: (-len(x), x))))
    + ")"
)

# Counts, multiplicities, degrees, dimensions and other explicit quantities.
SUFFIXES = (
    "つ", "本", "弦", "重点", "重根", "方向", "次元", "次",
    "頂点", "端点", "成分", "角度", "角形", "角", "項", "組", "弧",
    "点", "辺", "倍", "因子", "素因子", "素数", "通り", "対",
    "色", "座標", "直線", "根", "種類", "種", "回", "周",
    "軌道", "平面", "平坦", "割線", "定数", "代表", "類", "行",
    "列", "係数", "部分", "群", "体", "元", "球面", "候補", "族",
    "形", "配列", "面", "個", "値", "枚", "例", "媒介変数",
    "交点", "同値類", "剰余類", "スロット", "条件", "式", "関係",
    "添字", "階", "段", "章", "節", "相", "断面", "接線", "選択",
    "進", "分割", "分子", "分母", "者", "補題", "パラメータ",
    "球", "整数", "評価", "ベクトル", "関数", "系", "格子",
    "周期", "正弦", "局所", "補正", "共点", "ノルム", "零方向",
    "零成分", "零残基", "非零成分", "変数", "独立関係", "断面",
    "位数", "指標", "標準族", "平行辺", "直径", "ステップ",
    "比", "配置", "重交点", "重以上", "重以下", "位置", "共役",
    "定理", "導手", "軸", "指数", "独立短関係", "径数", "大相関",
    "スペクトル", "多項式", "集合", "乗根", "偶", "奇", "の冪根",
    "重以上", "重以下", "重交点", "番目", "単体",
)

FIXED_PATTERN = re.compile(
    r"(?<![第〇一二三四五六七八九十百千])(?:"
    + "|".join(map(re.escape, sorted(set(FIXED), key=lambda x: (-len(x), x))))
    + r"|一方(?!向))"
)
SUFFIX = "|".join(map(re.escape, sorted(set(SUFFIXES), key=lambda x: (-len(x), x))))
COUNT = re.compile(
    rf"(?P<ordinal>第(?P<ordinal_number>{NUM}))"
    rf"|(?P<fraction>{NUM}分の{NUM})"
    rf"|(?P<power>{NUM})(?=乗(?!根))"
    rf"|(?P<quantity>(?:{NUM}|[0-9]+)(?:[・、〜～](?:{NUM}|[0-9]+))*)(?={SUFFIX})"
)
ZERO = re.compile(
    r"(?<!非)零(?=で|とな|とす|に等|にな|なら|の場合|のとき|を取|を得"
    r"|に収束|に近|に戻|に移|にす|には|のみ|も|の|か|と置|という|を与|を含"
    r"|次元|通り|変数|個|[・、][〇一二三四五六七八九十0-9]|[、。；;）)])"
)
DEGREE = re.compile(rf"(?P<number>{NUM})(?=度(?:だけ|ずつ|除け|同じ|回))")

# Preserve literal code, links and verbatim quotations, including bibliography
# titles. Japanese text within normal LaTeX captions and math text is eligible.
LITERAL = re.compile(
    r"(?ms)^\x60{3}.*?^\x60{3}[^\n]*$|\x60[^\x60\n]+\x60"
    r"|\\begin\{thebibliography\}.*?\\end\{thebibliography\}"
    r"|\\begin\{(?:verbatim|Verbatim|lstlisting|minted)\}.*?\\end\{(?:verbatim|Verbatim|lstlisting|minted)\}"
    r"|\\(?:url|path|label|ref|eqref|cite|includegraphics|input|texttt)\{[^}]*\}"
    r"|https?://[^\s)>}\]]+"
)


def arabic(number):
    if all(c in DIGITS for c in number):
        return "".join(str(DIGITS[c]) for c in number)
    total = digit = 0
    for c in number:
        if c in DIGITS:
            digit = DIGITS[c]
        else:
            total += (digit or 1) * UNITS[c]
            digit = 0
    return str(total + digit)


def replace_count(match):
    if match["ordinal"]:
        return "第" + arabic(match["ordinal_number"])
    if match["fraction"]:
        denominator, numerator = match["fraction"].split("分の")
        return arabic(denominator) + "分の" + arabic(numerator)
    if match["power"]:
        number = arabic(match["power"])
        return number if int(number) >= 4 else match["power"]
    return re.sub(NUM, lambda part: arabic(part[0]), match["quantity"])


def map_unprotected(text, pattern, transform):
    chunks = []
    start = 0
    for m in pattern.finditer(text):
        chunks.extend((transform(text[start:m.start()]), m[0]))
        start = m.end()
    chunks.append(transform(text[start:]))
    return "".join(chunks)


def normalize_prose(text):
    def counts(s):
        s = COUNT.sub(replace_count, s)
        s = DEGREE.sub(lambda m: arabic(m["number"]), s)
        return ZERO.sub("0", s)

    text = text.translate(str.maketrans("０１２３４５６７８９", "0123456789"))
    text = ARABIC_TERM_PATTERN.sub(lambda m: ARABIC_TERMS[m[0]], text)
    text = map_unprotected(text, FIXED_PATTERN, counts)
    return text.replace("，", "、").replace("．", "。")


def normalize(text):
    return map_unprotected(text, LITERAL, normalize_prose)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+", type=Path)
    parser.add_argument("--write", action="store_true", help="Apply the proposed notation changes")
    args = parser.parse_args()
    changed = False
    for path in args.files:
        before = path.read_bytes().decode("utf-8")
        after = normalize(before)
        if before == after:
            continue
        changed = True
        if args.write:
            path.write_bytes(after.encode("utf-8"))
        else:
            print(path)
            for line, (old, new) in enumerate(zip(before.splitlines(), after.splitlines()), 1):
                if old != new:
                    print(f"  {line}: {old}\n      → {new}")
    return int(changed and not args.write)


if __name__ == "__main__":
    raise SystemExit(main())
