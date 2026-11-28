module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0028
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0029
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0030
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0031
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0004
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0005
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0006

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a1120 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0028.g1120 ⟨trivial, trivial, a1119, trivial⟩

theorem a1121 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1121 ⟨trivial, a1120, trivial⟩

theorem a1122 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0028.g1122 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1123 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0028.g1123 ⟨a1122, a1121, trivial, a1116, trivial, trivial⟩

theorem a1124 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0028.g1124 ⟨trivial, trivial, trivial, trivial⟩

theorem a1125 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0028.g1125 ⟨trivial, trivial, a1124, trivial⟩

theorem a1126 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0028.g1126 ⟨trivial, trivial, trivial, trivial⟩

theorem a1127 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0028.g1127 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1128 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0028.g1128 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1129 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1129 ⟨trivial, a1128, trivial⟩

theorem a1130 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0028.g1130 ⟨trivial, trivial, a1129, trivial⟩

theorem a1131 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1131 ⟨trivial, a1130, trivial⟩

theorem a1132 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0028.g1132 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1133 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0028.g1133 ⟨a1132, a1131, trivial, a1127, trivial, trivial⟩

theorem a1134 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1134 ⟨trivial, a1133, trivial⟩

theorem a1135 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0028.g1135 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1136 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0028.g1136 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1135, trivial⟩

theorem a1137 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 30 Block0028.g1137 ⟨a1136, a1134, a1126, a1125, trivial, trivial, trivial, trivial, a1123, trivial⟩

theorem a1138 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 6 Block0028.g1138 ⟨a1137, a1114, a1084, a1081, a1069, trivial, trivial, a1065, trivial⟩

theorem a1139 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0028.g1139 ⟨a1138, a1031, a945, trivial, trivial⟩

theorem a1140 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0028.g1140 ⟨trivial, trivial, trivial, trivial⟩

theorem a1141 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0028.g1141 ⟨trivial, trivial, trivial, trivial⟩

theorem a1142 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0028.g1142 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1141, trivial⟩

theorem a1143 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0028.g1143 ⟨a1142, trivial, trivial, trivial⟩

theorem a1144 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1144 ⟨trivial, a1143, trivial⟩

theorem a1145 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0028.g1145 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1146 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0028.g1146 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1147 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1147 ⟨trivial, a1146, trivial⟩

theorem a1148 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0028.g1148 ⟨trivial, a1147, trivial, trivial, trivial, trivial, trivial, a1145, trivial⟩

theorem a1149 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0028.g1149 ⟨a1148, a1144, a1140, trivial, trivial⟩

theorem a1150 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1150 ⟨trivial, a1149, trivial⟩

theorem a1151 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0028.g1151 ⟨a1150, a1139, trivial⟩

theorem a1152 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0028.g1152 ⟨trivial, trivial, trivial, trivial⟩

theorem a1153 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0028.g1153 ⟨trivial, trivial, trivial, trivial, a1152, trivial⟩

theorem a1154 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0028.g1154 ⟨trivial, trivial, trivial, trivial⟩

theorem a1155 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1155 ⟨trivial, a1154, trivial⟩

theorem a1156 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0028.g1156 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1157 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0028.g1157 ⟨a1156, a1155, trivial, a1153, trivial⟩

theorem a1158 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0028.g1158 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1159 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0028.g1159 ⟨trivial, a1158, trivial⟩

theorem a1160 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1160 ⟨trivial, a1159, trivial⟩

theorem a1161 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1161 ⟨trivial, a1160, trivial⟩

theorem a1162 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0029.g1162 ⟨trivial, trivial, trivial, trivial, a1161, trivial⟩

theorem a1163 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0029.g1163 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1164 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0029.g1164 ⟨a1163, a1162, trivial⟩

theorem a1165 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0029.g1165 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1166 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0029.g1166 ⟨trivial, trivial, trivial, a1165, trivial⟩

theorem a1167 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1167 ⟨trivial, a1166, trivial⟩

theorem a1168 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0029.g1168 ⟨trivial, trivial, a1167, trivial⟩

theorem a1169 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0029.g1169 ⟨trivial, trivial, trivial⟩

theorem a1170 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0029.g1170 ⟨trivial, trivial, trivial⟩

theorem a1171 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1171 ⟨trivial, a1170, trivial⟩

theorem a1172 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0029.g1172 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1173 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 22 Block0029.g1173 ⟨a1172, a1171, trivial, a1169, trivial, trivial, a1168, trivial⟩

theorem a1174 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0029.g1174 ⟨a1173, a1164, trivial, trivial⟩

theorem a1175 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1175 ⟨trivial, a1174, trivial⟩

theorem a1176 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0029.g1176 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1177 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1177 ⟨trivial, a1176, trivial⟩

theorem a1178 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0029.g1178 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1179 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0029.g1179 ⟨a1178, trivial, a1177, trivial, trivial⟩

theorem a1180 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0029.g1180 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1181 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0029.g1181 ⟨trivial, trivial, trivial, a1180, trivial⟩

theorem a1182 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0029.g1182 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1183 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0029.g1183 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1184 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0029.g1184 ⟨trivial, trivial, a1183, trivial⟩

theorem a1185 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0029.g1185 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1186 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1186 ⟨trivial, a1185, trivial⟩

theorem a1187 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1187 ⟨trivial, a1186, trivial⟩

theorem a1188 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1188 ⟨trivial, a1187, trivial⟩

theorem a1189 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0029.g1189 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1190 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0029.g1190 ⟨a1189, a1188, a1184, trivial, trivial⟩

theorem a1191 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0029.g1191 ⟨trivial, a1190, trivial⟩

theorem a1192 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0029.g1192 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1193 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 10 1022 Block0029.g1193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1192, trivial⟩

theorem a1194 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 78 Block0029.g1194 ⟨a1193, a1191, trivial, a1182, a1181, trivial, trivial, trivial, a1179, trivial⟩

theorem a1195 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0029.g1195 ⟨a1194, a1175, a1157, trivial, trivial⟩

theorem a1196 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0029.g1196 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1197 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0029.g1197 ⟨a1196, trivial⟩

theorem a1198 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0029.g1198 ⟨a1197, trivial⟩

theorem a1199 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0029.g1199 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1200 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0030.g1200 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1201 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0030.g1201 ⟨a1200, trivial⟩

theorem a1202 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0030.g1202 ⟨trivial, a1201, a1199, trivial⟩

theorem a1203 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0030.g1203 ⟨a1202, a1198, trivial⟩

theorem a1204 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0030.g1204 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1205 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0030.g1205 ⟨trivial, trivial, trivial, a1204, trivial⟩

theorem a1206 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0030.g1206 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1207 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0030.g1207 ⟨a1206, trivial, trivial, trivial⟩

theorem a1208 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0030.g1208 ⟨trivial, trivial, a1207, trivial⟩

theorem a1209 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0030.g1209 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1210 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0030.g1210 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1211 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0030.g1211 ⟨a1210, trivial, a1209, trivial⟩

theorem a1212 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0030.g1212 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1213 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0030.g1213 ⟨trivial, trivial, trivial, trivial, a1212, trivial⟩

theorem a1214 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1214 ⟨trivial, a1213, trivial⟩

theorem a1215 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0030.g1215 ⟨trivial, trivial, a1214, trivial⟩

theorem a1216 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0030.g1216 ⟨trivial, trivial, trivial, trivial⟩

theorem a1217 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0030.g1217 ⟨trivial, trivial, trivial, trivial⟩

theorem a1218 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0030.g1218 ⟨trivial, trivial, trivial, trivial⟩

theorem a1219 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1219 ⟨trivial, a1218, trivial⟩

theorem a1220 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0030.g1220 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1221 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 22 Block0030.g1221 ⟨a1220, a1219, a1217, trivial, a1216, trivial, trivial, a1215, trivial⟩

theorem a1222 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0030.g1222 ⟨a1221, trivial, a1211, trivial, trivial⟩

theorem a1223 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1223 ⟨trivial, a1222, trivial⟩

theorem a1224 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0030.g1224 ⟨trivial, trivial, trivial, trivial⟩

theorem a1225 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0030.g1225 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1226 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 13 Block0030.g1226 ⟨a1225, trivial, trivial, a1224, trivial, trivial⟩

theorem a1227 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0030.g1227 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1228 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0030.g1228 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1229 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0030.g1229 ⟨trivial, trivial, a1228, trivial⟩

theorem a1230 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0030.g1230 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1231 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0030.g1231 ⟨trivial, trivial, trivial⟩

theorem a1232 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0030.g1232 ⟨trivial, trivial, a1231, trivial⟩

theorem a1233 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1233 ⟨trivial, a1232, trivial⟩

theorem a1234 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0030.g1234 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1235 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0030.g1235 ⟨a1234, a1233, trivial, a1230, trivial, trivial⟩

theorem a1236 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0030.g1236 ⟨trivial, a1235, trivial⟩

theorem a1237 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0030.g1237 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1238 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 46 Block0030.g1238 ⟨a1237, a1236, a1229, trivial, a1227, trivial, trivial, trivial, a1226, trivial⟩

theorem a1239 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 1 Block0030.g1239 ⟨a1238, a1223, a1208, a1205, trivial, trivial⟩

theorem a1240 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0031.g1240 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1241 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0031.g1241 ⟨trivial, a1240, trivial⟩

theorem a1242 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0031.g1242 ⟨a1241, a1239, trivial⟩

theorem a1243 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0031.g1243 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1244 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0031.g1244 ⟨trivial, trivial, trivial, trivial⟩

theorem a1245 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0031.g1245 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1246 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0031.g1246 ⟨a1245, trivial, a1244, trivial, trivial⟩

theorem a1247 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0031.g1247 ⟨trivial, a1246, trivial⟩

theorem a1248 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0031.g1248 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1249 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 5 Block0031.g1249 ⟨a1248, a1247, trivial, a1243, trivial, trivial⟩

theorem a1250 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0031.g1250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1251 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0031.g1251 ⟨a1250, trivial, trivial, trivial, trivial, trivial⟩

theorem a1252 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0031.g1252 ⟨trivial, a1251, trivial⟩

theorem a1253 : GoodAt (mkPar 12 5) tab12 [5, 0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0031.g1253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1254 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 15 Block0031.g1254 ⟨a1253, a1252, trivial, trivial, trivial, trivial, trivial⟩

theorem a1255 : GoodAt (mkPar 12 5) tab12 [5, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0031.g1255 ⟨trivial, a1254, trivial⟩

theorem a1256 : GoodAt (mkPar 12 5) tab12 [6, 6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0031.g1256 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1257 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0031.g1257 ⟨a1256, a1255, trivial, trivial, trivial, trivial, a1249, trivial⟩

theorem a1258 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0031.g1258 ⟨a1257, a1242, a1203, trivial, trivial, trivial, a1195, trivial⟩

theorem a1259 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 6 Block0031.g1259 ⟨a1258, a1151, a914, trivial, trivial, a894, trivial⟩

theorem a1260 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0031.g1260 ⟨a1259, a696, trivial, trivial⟩

theorem a1261 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0031.g1261 ⟨trivial, trivial, trivial, trivial⟩

theorem a1262 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0031.g1262 ⟨trivial, a1261, trivial⟩

theorem a1263 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0031.g1263 ⟨a1262, trivial⟩

theorem a1264 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0031.g1264 ⟨trivial, trivial, trivial, trivial⟩

theorem a1265 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0031.g1265 ⟨trivial, trivial, trivial, trivial⟩

theorem a1266 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0031.g1266 ⟨trivial, a1265, trivial⟩

theorem a1267 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0031.g1267 ⟨trivial, a1266, a1264, trivial⟩

theorem a1268 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0031.g1268 ⟨a1267, a1263, trivial⟩

theorem a1269 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0031.g1269 ⟨trivial, trivial, trivial⟩

theorem a1270 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0031.g1270 ⟨trivial, trivial, trivial⟩

theorem a1271 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0031.g1271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1272 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0031.g1272 ⟨a1271, trivial, a1270, trivial⟩

theorem a1273 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0031.g1273 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1274 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0031.g1274 ⟨trivial, trivial, trivial, trivial, trivial, a1273, trivial⟩

theorem a1275 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 30 Block0031.g1275 ⟨a1274, trivial, trivial, trivial, trivial, a1272, trivial⟩

theorem a1276 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0031.g1276 ⟨a1275, a1269, trivial, trivial⟩

theorem a1277 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0031.g1277 ⟨trivial, a1276, trivial⟩

theorem a1278 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0031.g1278 ⟨trivial, trivial, trivial, trivial⟩

theorem a1279 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0031.g1279 ⟨a1278, a1277, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
