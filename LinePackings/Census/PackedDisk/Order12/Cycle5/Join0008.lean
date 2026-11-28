module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0032
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0033
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0034
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0035
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0007

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a1280 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0032.g1280 ⟨trivial, trivial, trivial⟩

theorem a1281 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0032.g1281 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1282 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1282 ⟨trivial, a1281, trivial⟩

theorem a1283 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0032.g1283 ⟨trivial, trivial, a1282, trivial⟩

theorem a1284 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0032.g1284 ⟨trivial, trivial, trivial, trivial⟩

theorem a1285 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1285 ⟨trivial, a1284, trivial⟩

theorem a1286 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 190 Block0032.g1286 ⟨trivial, a1285, trivial, trivial, trivial, trivial, trivial, a1283, trivial⟩

theorem a1287 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0032.g1287 ⟨a1286, trivial, a1280, trivial, trivial⟩

theorem a1288 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0032.g1288 ⟨trivial, trivial, trivial⟩

theorem a1289 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1289 ⟨trivial, a1288, trivial⟩

theorem a1290 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0032.g1290 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1291 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0032.g1291 ⟨a1290, a1289, trivial, trivial, trivial⟩

theorem a1292 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1292 ⟨trivial, a1291, trivial⟩

theorem a1293 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1293 ⟨trivial, a1292, trivial⟩

theorem a1294 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0032.g1294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1295 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0032.g1295 ⟨a1294, trivial, trivial, trivial⟩

theorem a1296 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0032.g1296 ⟨a1295, trivial⟩

theorem a1297 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0032.g1297 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1298 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0032.g1298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1297, trivial⟩

theorem a1299 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 14 Block0032.g1299 ⟨a1298, a1296, a1293, trivial, trivial, trivial, a1287, trivial⟩

theorem a1300 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0032.g1300 ⟨a1299, a1279, trivial, trivial⟩

theorem a1301 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0032.g1301 ⟨trivial, trivial, trivial, trivial⟩

theorem a1302 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1302 ⟨trivial, a1301, trivial⟩

theorem a1303 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0032.g1303 ⟨a1302, a1300, trivial⟩

theorem a1304 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0032.g1304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1305 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0032.g1305 ⟨a1304, trivial, trivial, trivial⟩

theorem a1306 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0032.g1306 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1307 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0032.g1307 ⟨a1306, trivial, trivial, trivial⟩

theorem a1308 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1308 ⟨trivial, a1307, trivial⟩

theorem a1309 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0032.g1309 ⟨trivial, a1308, trivial, a1305, trivial⟩

theorem a1310 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0032.g1310 ⟨a1309, a1303, a1268, trivial⟩

theorem a1311 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0032.g1311 ⟨trivial, trivial, trivial⟩

theorem a1312 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1312 ⟨trivial, a1311, trivial⟩

theorem a1313 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0032.g1313 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1314 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1314 ⟨trivial, a1313, trivial⟩

theorem a1315 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0032.g1315 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1316 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0032.g1316 ⟨a1315, trivial, a1314, trivial⟩

theorem a1317 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0032.g1317 ⟨trivial, trivial, trivial⟩

theorem a1318 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0032.g1318 ⟨trivial, a1317, trivial⟩

theorem a1319 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0032.g1319 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1320 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0033.g1320 ⟨trivial, trivial, trivial, trivial, trivial, a1319, trivial⟩

theorem a1321 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0033.g1321 ⟨a1320, a1318, trivial, trivial, trivial, a1316, trivial⟩

theorem a1322 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0033.g1322 ⟨a1321, a1312, trivial, trivial⟩

theorem a1323 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0033.g1323 ⟨trivial, trivial, trivial⟩

theorem a1324 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0033.g1324 ⟨trivial, trivial, trivial⟩

theorem a1325 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0033.g1325 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1326 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0033.g1326 ⟨a1325, trivial, a1324, trivial⟩

theorem a1327 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0033.g1327 ⟨trivial, trivial, trivial⟩

theorem a1328 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0033.g1328 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1329 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 62 Block0033.g1329 ⟨trivial, trivial, trivial, trivial, trivial, a1328, trivial⟩

theorem a1330 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 14 Block0033.g1330 ⟨a1329, a1327, trivial, trivial, trivial, a1326, trivial⟩

theorem a1331 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0033.g1331 ⟨a1330, a1323, trivial, trivial⟩

theorem a1332 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1332 ⟨trivial, a1331, trivial⟩

theorem a1333 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0033.g1333 ⟨trivial, trivial, trivial, trivial⟩

theorem a1334 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0033.g1334 ⟨trivial, trivial, trivial, a1333, trivial⟩

theorem a1335 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0033.g1335 ⟨a1334, a1332, trivial, a1322, trivial⟩

theorem a1336 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0033.g1336 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1337 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1337 ⟨trivial, a1336, trivial⟩

theorem a1338 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1338 ⟨trivial, a1337, trivial⟩

theorem a1339 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1339 ⟨trivial, a1338, trivial⟩

theorem a1340 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1340 ⟨trivial, a1339, trivial⟩

theorem a1341 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1341 ⟨trivial, a1340, trivial⟩

theorem a1342 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0033.g1342 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1343 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0033.g1343 ⟨a1342, a1341, trivial, trivial⟩

theorem a1344 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0033.g1344 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1345 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0033.g1345 ⟨trivial, trivial, trivial, trivial⟩

theorem a1346 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1346 ⟨trivial, a1345, trivial⟩

theorem a1347 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0033.g1347 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1348 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 4 Block0033.g1348 ⟨a1347, a1346, trivial, a1344, a1343, trivial⟩

theorem a1349 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0033.g1349 ⟨a1348, a1335, trivial⟩

theorem a1350 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0033.g1350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1351 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 15 Block0033.g1351 ⟨a1350, trivial, trivial, trivial, trivial, trivial⟩

theorem a1352 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1352 ⟨trivial, a1351, trivial⟩

theorem a1353 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1353 ⟨trivial, a1352, trivial⟩

theorem a1354 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1354 ⟨trivial, a1353, trivial⟩

theorem a1355 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0033.g1355 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1356 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1356 ⟨trivial, a1355, trivial⟩

theorem a1357 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1357 ⟨trivial, a1356, trivial⟩

theorem a1358 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1358 ⟨trivial, a1357, trivial⟩

theorem a1359 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0033.g1359 ⟨trivial, a1358, trivial⟩

theorem a1360 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0034.g1360 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1361 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 2 Block0034.g1361 ⟨a1360, a1359, trivial, a1354, trivial⟩

theorem a1362 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0034.g1362 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1363 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1363 ⟨trivial, a1362, trivial⟩

theorem a1364 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1364 ⟨trivial, a1363, trivial⟩

theorem a1365 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1365 ⟨trivial, a1364, trivial⟩

theorem a1366 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0034.g1366 ⟨trivial, trivial, trivial, trivial, a1365, trivial⟩

theorem a1367 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0034.g1367 ⟨a1366, a1361, trivial⟩

theorem a1368 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0034.g1368 ⟨trivial, trivial, trivial, trivial⟩

theorem a1369 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0034.g1369 ⟨trivial, a1368, trivial, trivial, trivial, trivial⟩

theorem a1370 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0034.g1370 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1371 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1371 ⟨trivial, a1370, trivial⟩

theorem a1372 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0034.g1372 ⟨trivial, a1371, trivial, a1369, trivial⟩

theorem a1373 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1373 ⟨trivial, a1372, trivial⟩

theorem a1374 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 6 63 Block0034.g1374 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1375 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0034.g1375 ⟨a1374, trivial, a1373, trivial⟩

theorem a1376 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0034.g1376 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1377 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1377 ⟨trivial, a1376, trivial⟩

theorem a1378 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0034.g1378 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1379 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0034.g1379 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1380 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0034.g1380 ⟨trivial, trivial, trivial, a1379, trivial⟩

theorem a1381 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1381 ⟨trivial, a1380, trivial⟩

theorem a1382 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0034.g1382 ⟨trivial, trivial, a1381, trivial⟩

theorem a1383 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1383 ⟨trivial, a1382, trivial⟩

theorem a1384 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0034.g1384 ⟨trivial, trivial, trivial⟩

theorem a1385 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0034.g1385 ⟨trivial, trivial, a1384, trivial⟩

theorem a1386 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 9 510 Block0034.g1386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1385, trivial⟩

theorem a1387 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 38 Block0034.g1387 ⟨a1386, a1383, trivial, a1378, a1377, trivial, trivial, a1375, trivial⟩

theorem a1388 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0034.g1388 ⟨a1387, trivial, a1367, trivial, trivial⟩

theorem a1389 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0034.g1389 ⟨trivial, trivial, trivial⟩

theorem a1390 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0034.g1390 ⟨trivial, trivial, trivial⟩

theorem a1391 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1391 ⟨trivial, a1390, trivial⟩

theorem a1392 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0034.g1392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1393 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0034.g1393 ⟨a1392, a1391, trivial, trivial, trivial⟩

theorem a1394 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0034.g1394 ⟨trivial, trivial, trivial⟩

theorem a1395 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1395 ⟨trivial, a1394, trivial⟩

theorem a1396 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0034.g1396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1397 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 3 Block0034.g1397 ⟨a1396, a1395, trivial, trivial, trivial⟩

theorem a1398 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0034.g1398 ⟨trivial, a1397, trivial⟩

theorem a1399 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0034.g1399 ⟨trivial, a1398, trivial, a1393, trivial⟩

theorem a1400 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0035.g1400 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1401 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0035.g1401 ⟨a1400, a1399, trivial⟩

theorem a1402 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0035.g1402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1403 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0035.g1403 ⟨a1402, trivial, trivial, trivial⟩

theorem a1404 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0035.g1404 ⟨trivial, trivial, trivial, trivial⟩

theorem a1405 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0035.g1405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a1404, trivial⟩

theorem a1406 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0035.g1406 ⟨a1405, trivial, trivial, trivial⟩

theorem a1407 : GoodAt (mkPar 12 5) tab12 [2, 5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1407 ⟨trivial, a1406, trivial⟩

theorem a1408 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0035.g1408 ⟨trivial, a1407, trivial, a1403, trivial⟩

theorem a1409 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0035.g1409 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1410 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1410 ⟨trivial, a1409, trivial⟩

theorem a1411 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1411 ⟨trivial, a1410, trivial⟩

theorem a1412 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1412 ⟨trivial, a1411, trivial⟩

theorem a1413 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0035.g1413 ⟨trivial, trivial, trivial, a1412, trivial⟩

theorem a1414 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0035.g1414 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1415 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0035.g1415 ⟨a1414, a1413, trivial⟩

theorem a1416 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0035.g1416 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a1417 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0035.g1417 ⟨trivial, trivial, trivial, a1416, trivial⟩

theorem a1418 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1418 ⟨trivial, a1417, trivial⟩

theorem a1419 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0035.g1419 ⟨trivial, trivial, a1418, trivial⟩

theorem a1420 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0035.g1420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1421 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1421 ⟨trivial, a1420, trivial⟩

theorem a1422 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1422 ⟨trivial, a1421, trivial⟩

theorem a1423 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1423 ⟨trivial, a1422, trivial⟩

theorem a1424 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0035.g1424 ⟨trivial, trivial, trivial, trivial⟩

theorem a1425 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 8 254 Block0035.g1425 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a1424, trivial⟩

theorem a1426 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 7 30 Block0035.g1426 ⟨a1425, a1423, trivial, trivial, trivial, trivial, a1419, trivial⟩

theorem a1427 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0035.g1427 ⟨a1426, a1415, trivial, trivial⟩

theorem a1428 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1428 ⟨trivial, a1427, trivial⟩

theorem a1429 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0035.g1429 ⟨trivial, trivial, trivial⟩

theorem a1430 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1430 ⟨trivial, a1429, trivial⟩

theorem a1431 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 5 30 Block0035.g1431 ⟨trivial, trivial, trivial, trivial, a1430, trivial⟩

theorem a1432 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0035.g1432 ⟨trivial, trivial, a1431, trivial⟩

theorem a1433 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0035.g1433 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1434 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0035.g1434 ⟨trivial, trivial, trivial, a1433, trivial⟩

theorem a1435 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1435 ⟨trivial, a1434, trivial⟩

theorem a1436 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0035.g1436 ⟨trivial, trivial, a1435, trivial⟩

theorem a1437 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0035.g1437 ⟨trivial, a1436, trivial⟩

theorem a1438 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0035.g1438 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a1439 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0] :=
  good_split _ _ 300 _ 1 0 Block0035.g1439 ⟨a1438, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
