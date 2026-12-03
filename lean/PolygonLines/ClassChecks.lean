import PolygonLines.ClassData.Class1
import PolygonLines.ClassData.Class11
import PolygonLines.ClassData.Class21
import PolygonLines.ClassData.Class31
import PolygonLines.ClassData.Class41
import PolygonLines.ClassData.Class51
import PolygonLines.ClassData.Class61
import PolygonLines.ClassData.Class71
import PolygonLines.ClassData.Class81
import PolygonLines.ClassData.Class91
import PolygonLines.ClassData.Class101
import PolygonLines.ClassData.Class111
import PolygonLines.ClassData.Class121
import PolygonLines.ClassData.Class131
import PolygonLines.ClassData.Class141
import PolygonLines.ClassData.Class151
import PolygonLines.ClassData.Class161
import PolygonLines.ClassData.Class171
import PolygonLines.ClassData.Class181
import PolygonLines.ClassData.Class191
import PolygonLines.ClassData.Class201
import PolygonLines.ClassData.Class211
import PolygonLines.ClassData.Class221
import PolygonLines.ClassData.Class231
import PolygonLines.ClassData.Class241
import PolygonLines.ClassData.Class251
import PolygonLines.ClassData.Class261
import PolygonLines.ClassData.Class271
import PolygonLines.ClassData.Class281
import PolygonLines.ClassData.Class291
import PolygonLines.ClassData.Class301
import PolygonLines.ClassData.Class311
import PolygonLines.ClassData.Class321
import PolygonLines.ClassData.Class331
import PolygonLines.ClassData.Class341
import PolygonLines.ClassData.Class351
import PolygonLines.ClassData.Class361
import PolygonLines.ClassData.Class371
import PolygonLines.ClassData.Class381
import PolygonLines.ClassData.Class391
import PolygonLines.ClassData.Class401
import PolygonLines.ClassData.Class411
import PolygonLines.ClassData.Class421
import PolygonLines.ClassData.Class431
import PolygonLines.ClassData.Class441
import PolygonLines.ClassData.Class451
import PolygonLines.ClassData.Class461
import PolygonLines.ClassData.Class471
import PolygonLines.ClassData.Class481
import PolygonLines.ClassData.Class491
import PolygonLines.ClassData.Class501
import PolygonLines.ClassData.Class511
import PolygonLines.ClassData.Class521
import PolygonLines.ClassData.Class531
import PolygonLines.ClassData.Class541
import PolygonLines.ClassData.Class551
import PolygonLines.ClassData.Class561
import PolygonLines.ClassData.Class571
import PolygonLines.ClassData.Class581
import PolygonLines.ClassData.Class591
import PolygonLines.ClassData.Class601
import PolygonLines.ClassData.Class611
import PolygonLines.ClassData.Class621
import PolygonLines.ClassData.Class631
import PolygonLines.ClassData.Class641
import PolygonLines.ClassData.Class651
import PolygonLines.ClassData.Class661
import PolygonLines.ClassData.Class671
import PolygonLines.ClassData.Class681
import PolygonLines.ClassData.Class691
import PolygonLines.ClassData.Class701
import PolygonLines.ClassData.Class711
import PolygonLines.ClassData.Class721
import PolygonLines.ClassData.Class731
import PolygonLines.ClassData.Class741
import PolygonLines.ClassData.Class751
import PolygonLines.ClassData.Class761
import PolygonLines.ClassData.Class771
import PolygonLines.ClassData.Class781
import PolygonLines.ClassData.Class791
import PolygonLines.ClassData.Class801
import PolygonLines.ClassData.Class811
import PolygonLines.ClassData.Class821
import PolygonLines.ClassData.Class831
import PolygonLines.ClassData.Class841
import PolygonLines.ClassData.Class851
import PolygonLines.ClassData.Class861
import PolygonLines.ClassData.Class871
import PolygonLines.ClassData.Class881
import PolygonLines.ClassData.Class891
import PolygonLines.ClassData.Class901
import PolygonLines.ClassData.Class911
import PolygonLines.ClassData.Class921
import PolygonLines.ClassData.Class931
import PolygonLines.ClassData.Class941
import PolygonLines.ClassData.Class951
import PolygonLines.ClassData.Class961
import PolygonLines.ClassData.Class971
import PolygonLines.ClassData.Class981
import PolygonLines.ClassData.Class991
import PolygonLines.ClassData.Class1001
import PolygonLines.ClassData.Class1011
import PolygonLines.ClassData.Class1021
import PolygonLines.ClassData.Class1031
import PolygonLines.ClassData.Class1041
import PolygonLines.ClassData.Class1051
import PolygonLines.ClassData.Class1061
import PolygonLines.ClassData.Class1071
import PolygonLines.ClassData.Class1081
import PolygonLines.ClassData.Class1091
import PolygonLines.ClassData.Class1101
import PolygonLines.ClassData.Class1111
import PolygonLines.ClassData.Class1121
import PolygonLines.ClassData.Class1131
import PolygonLines.ClassData.Class1141
import PolygonLines.ClassData.Class1151
import PolygonLines.ClassData.Class1161
import PolygonLines.ClassData.Class1171
import PolygonLines.ClassData.Class1181
import PolygonLines.ClassData.Class1191
import PolygonLines.ClassData.Class1201
import PolygonLines.ClassData.Class1211
import PolygonLines.ClassData.Class1221
import PolygonLines.ClassData.Class1231
import PolygonLines.ClassData.Class1241
import PolygonLines.ClassData.Class1251

/-! The identities on all even residue classes modulo `2520`. -/

namespace PolygonLines.FL

theorem class_all : ∀ i, 1 ≤ i → i ≤ 1260 → classOK (2 * i) = true := by
  intro i h1 h2
  rcases Nat.lt_or_ge i 11 with h | g0
  · exact class_1 i (by omega) h
  rcases Nat.lt_or_ge i 21 with h | g1
  · exact class_11 i (by omega) h
  rcases Nat.lt_or_ge i 31 with h | g2
  · exact class_21 i (by omega) h
  rcases Nat.lt_or_ge i 41 with h | g3
  · exact class_31 i (by omega) h
  rcases Nat.lt_or_ge i 51 with h | g4
  · exact class_41 i (by omega) h
  rcases Nat.lt_or_ge i 61 with h | g5
  · exact class_51 i (by omega) h
  rcases Nat.lt_or_ge i 71 with h | g6
  · exact class_61 i (by omega) h
  rcases Nat.lt_or_ge i 81 with h | g7
  · exact class_71 i (by omega) h
  rcases Nat.lt_or_ge i 91 with h | g8
  · exact class_81 i (by omega) h
  rcases Nat.lt_or_ge i 101 with h | g9
  · exact class_91 i (by omega) h
  rcases Nat.lt_or_ge i 111 with h | g10
  · exact class_101 i (by omega) h
  rcases Nat.lt_or_ge i 121 with h | g11
  · exact class_111 i (by omega) h
  rcases Nat.lt_or_ge i 131 with h | g12
  · exact class_121 i (by omega) h
  rcases Nat.lt_or_ge i 141 with h | g13
  · exact class_131 i (by omega) h
  rcases Nat.lt_or_ge i 151 with h | g14
  · exact class_141 i (by omega) h
  rcases Nat.lt_or_ge i 161 with h | g15
  · exact class_151 i (by omega) h
  rcases Nat.lt_or_ge i 171 with h | g16
  · exact class_161 i (by omega) h
  rcases Nat.lt_or_ge i 181 with h | g17
  · exact class_171 i (by omega) h
  rcases Nat.lt_or_ge i 191 with h | g18
  · exact class_181 i (by omega) h
  rcases Nat.lt_or_ge i 201 with h | g19
  · exact class_191 i (by omega) h
  rcases Nat.lt_or_ge i 211 with h | g20
  · exact class_201 i (by omega) h
  rcases Nat.lt_or_ge i 221 with h | g21
  · exact class_211 i (by omega) h
  rcases Nat.lt_or_ge i 231 with h | g22
  · exact class_221 i (by omega) h
  rcases Nat.lt_or_ge i 241 with h | g23
  · exact class_231 i (by omega) h
  rcases Nat.lt_or_ge i 251 with h | g24
  · exact class_241 i (by omega) h
  rcases Nat.lt_or_ge i 261 with h | g25
  · exact class_251 i (by omega) h
  rcases Nat.lt_or_ge i 271 with h | g26
  · exact class_261 i (by omega) h
  rcases Nat.lt_or_ge i 281 with h | g27
  · exact class_271 i (by omega) h
  rcases Nat.lt_or_ge i 291 with h | g28
  · exact class_281 i (by omega) h
  rcases Nat.lt_or_ge i 301 with h | g29
  · exact class_291 i (by omega) h
  rcases Nat.lt_or_ge i 311 with h | g30
  · exact class_301 i (by omega) h
  rcases Nat.lt_or_ge i 321 with h | g31
  · exact class_311 i (by omega) h
  rcases Nat.lt_or_ge i 331 with h | g32
  · exact class_321 i (by omega) h
  rcases Nat.lt_or_ge i 341 with h | g33
  · exact class_331 i (by omega) h
  rcases Nat.lt_or_ge i 351 with h | g34
  · exact class_341 i (by omega) h
  rcases Nat.lt_or_ge i 361 with h | g35
  · exact class_351 i (by omega) h
  rcases Nat.lt_or_ge i 371 with h | g36
  · exact class_361 i (by omega) h
  rcases Nat.lt_or_ge i 381 with h | g37
  · exact class_371 i (by omega) h
  rcases Nat.lt_or_ge i 391 with h | g38
  · exact class_381 i (by omega) h
  rcases Nat.lt_or_ge i 401 with h | g39
  · exact class_391 i (by omega) h
  rcases Nat.lt_or_ge i 411 with h | g40
  · exact class_401 i (by omega) h
  rcases Nat.lt_or_ge i 421 with h | g41
  · exact class_411 i (by omega) h
  rcases Nat.lt_or_ge i 431 with h | g42
  · exact class_421 i (by omega) h
  rcases Nat.lt_or_ge i 441 with h | g43
  · exact class_431 i (by omega) h
  rcases Nat.lt_or_ge i 451 with h | g44
  · exact class_441 i (by omega) h
  rcases Nat.lt_or_ge i 461 with h | g45
  · exact class_451 i (by omega) h
  rcases Nat.lt_or_ge i 471 with h | g46
  · exact class_461 i (by omega) h
  rcases Nat.lt_or_ge i 481 with h | g47
  · exact class_471 i (by omega) h
  rcases Nat.lt_or_ge i 491 with h | g48
  · exact class_481 i (by omega) h
  rcases Nat.lt_or_ge i 501 with h | g49
  · exact class_491 i (by omega) h
  rcases Nat.lt_or_ge i 511 with h | g50
  · exact class_501 i (by omega) h
  rcases Nat.lt_or_ge i 521 with h | g51
  · exact class_511 i (by omega) h
  rcases Nat.lt_or_ge i 531 with h | g52
  · exact class_521 i (by omega) h
  rcases Nat.lt_or_ge i 541 with h | g53
  · exact class_531 i (by omega) h
  rcases Nat.lt_or_ge i 551 with h | g54
  · exact class_541 i (by omega) h
  rcases Nat.lt_or_ge i 561 with h | g55
  · exact class_551 i (by omega) h
  rcases Nat.lt_or_ge i 571 with h | g56
  · exact class_561 i (by omega) h
  rcases Nat.lt_or_ge i 581 with h | g57
  · exact class_571 i (by omega) h
  rcases Nat.lt_or_ge i 591 with h | g58
  · exact class_581 i (by omega) h
  rcases Nat.lt_or_ge i 601 with h | g59
  · exact class_591 i (by omega) h
  rcases Nat.lt_or_ge i 611 with h | g60
  · exact class_601 i (by omega) h
  rcases Nat.lt_or_ge i 621 with h | g61
  · exact class_611 i (by omega) h
  rcases Nat.lt_or_ge i 631 with h | g62
  · exact class_621 i (by omega) h
  rcases Nat.lt_or_ge i 641 with h | g63
  · exact class_631 i (by omega) h
  rcases Nat.lt_or_ge i 651 with h | g64
  · exact class_641 i (by omega) h
  rcases Nat.lt_or_ge i 661 with h | g65
  · exact class_651 i (by omega) h
  rcases Nat.lt_or_ge i 671 with h | g66
  · exact class_661 i (by omega) h
  rcases Nat.lt_or_ge i 681 with h | g67
  · exact class_671 i (by omega) h
  rcases Nat.lt_or_ge i 691 with h | g68
  · exact class_681 i (by omega) h
  rcases Nat.lt_or_ge i 701 with h | g69
  · exact class_691 i (by omega) h
  rcases Nat.lt_or_ge i 711 with h | g70
  · exact class_701 i (by omega) h
  rcases Nat.lt_or_ge i 721 with h | g71
  · exact class_711 i (by omega) h
  rcases Nat.lt_or_ge i 731 with h | g72
  · exact class_721 i (by omega) h
  rcases Nat.lt_or_ge i 741 with h | g73
  · exact class_731 i (by omega) h
  rcases Nat.lt_or_ge i 751 with h | g74
  · exact class_741 i (by omega) h
  rcases Nat.lt_or_ge i 761 with h | g75
  · exact class_751 i (by omega) h
  rcases Nat.lt_or_ge i 771 with h | g76
  · exact class_761 i (by omega) h
  rcases Nat.lt_or_ge i 781 with h | g77
  · exact class_771 i (by omega) h
  rcases Nat.lt_or_ge i 791 with h | g78
  · exact class_781 i (by omega) h
  rcases Nat.lt_or_ge i 801 with h | g79
  · exact class_791 i (by omega) h
  rcases Nat.lt_or_ge i 811 with h | g80
  · exact class_801 i (by omega) h
  rcases Nat.lt_or_ge i 821 with h | g81
  · exact class_811 i (by omega) h
  rcases Nat.lt_or_ge i 831 with h | g82
  · exact class_821 i (by omega) h
  rcases Nat.lt_or_ge i 841 with h | g83
  · exact class_831 i (by omega) h
  rcases Nat.lt_or_ge i 851 with h | g84
  · exact class_841 i (by omega) h
  rcases Nat.lt_or_ge i 861 with h | g85
  · exact class_851 i (by omega) h
  rcases Nat.lt_or_ge i 871 with h | g86
  · exact class_861 i (by omega) h
  rcases Nat.lt_or_ge i 881 with h | g87
  · exact class_871 i (by omega) h
  rcases Nat.lt_or_ge i 891 with h | g88
  · exact class_881 i (by omega) h
  rcases Nat.lt_or_ge i 901 with h | g89
  · exact class_891 i (by omega) h
  rcases Nat.lt_or_ge i 911 with h | g90
  · exact class_901 i (by omega) h
  rcases Nat.lt_or_ge i 921 with h | g91
  · exact class_911 i (by omega) h
  rcases Nat.lt_or_ge i 931 with h | g92
  · exact class_921 i (by omega) h
  rcases Nat.lt_or_ge i 941 with h | g93
  · exact class_931 i (by omega) h
  rcases Nat.lt_or_ge i 951 with h | g94
  · exact class_941 i (by omega) h
  rcases Nat.lt_or_ge i 961 with h | g95
  · exact class_951 i (by omega) h
  rcases Nat.lt_or_ge i 971 with h | g96
  · exact class_961 i (by omega) h
  rcases Nat.lt_or_ge i 981 with h | g97
  · exact class_971 i (by omega) h
  rcases Nat.lt_or_ge i 991 with h | g98
  · exact class_981 i (by omega) h
  rcases Nat.lt_or_ge i 1001 with h | g99
  · exact class_991 i (by omega) h
  rcases Nat.lt_or_ge i 1011 with h | g100
  · exact class_1001 i (by omega) h
  rcases Nat.lt_or_ge i 1021 with h | g101
  · exact class_1011 i (by omega) h
  rcases Nat.lt_or_ge i 1031 with h | g102
  · exact class_1021 i (by omega) h
  rcases Nat.lt_or_ge i 1041 with h | g103
  · exact class_1031 i (by omega) h
  rcases Nat.lt_or_ge i 1051 with h | g104
  · exact class_1041 i (by omega) h
  rcases Nat.lt_or_ge i 1061 with h | g105
  · exact class_1051 i (by omega) h
  rcases Nat.lt_or_ge i 1071 with h | g106
  · exact class_1061 i (by omega) h
  rcases Nat.lt_or_ge i 1081 with h | g107
  · exact class_1071 i (by omega) h
  rcases Nat.lt_or_ge i 1091 with h | g108
  · exact class_1081 i (by omega) h
  rcases Nat.lt_or_ge i 1101 with h | g109
  · exact class_1091 i (by omega) h
  rcases Nat.lt_or_ge i 1111 with h | g110
  · exact class_1101 i (by omega) h
  rcases Nat.lt_or_ge i 1121 with h | g111
  · exact class_1111 i (by omega) h
  rcases Nat.lt_or_ge i 1131 with h | g112
  · exact class_1121 i (by omega) h
  rcases Nat.lt_or_ge i 1141 with h | g113
  · exact class_1131 i (by omega) h
  rcases Nat.lt_or_ge i 1151 with h | g114
  · exact class_1141 i (by omega) h
  rcases Nat.lt_or_ge i 1161 with h | g115
  · exact class_1151 i (by omega) h
  rcases Nat.lt_or_ge i 1171 with h | g116
  · exact class_1161 i (by omega) h
  rcases Nat.lt_or_ge i 1181 with h | g117
  · exact class_1171 i (by omega) h
  rcases Nat.lt_or_ge i 1191 with h | g118
  · exact class_1181 i (by omega) h
  rcases Nat.lt_or_ge i 1201 with h | g119
  · exact class_1191 i (by omega) h
  rcases Nat.lt_or_ge i 1211 with h | g120
  · exact class_1201 i (by omega) h
  rcases Nat.lt_or_ge i 1221 with h | g121
  · exact class_1211 i (by omega) h
  rcases Nat.lt_or_ge i 1231 with h | g122
  · exact class_1221 i (by omega) h
  rcases Nat.lt_or_ge i 1241 with h | g123
  · exact class_1231 i (by omega) h
  rcases Nat.lt_or_ge i 1251 with h | g124
  · exact class_1241 i (by omega) h
  exact class_1251 i (by omega) (by omega)

end PolygonLines.FL
