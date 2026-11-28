module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_15_gram233_run : box30328_15_gram232_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram232_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram232_left

private def box30328_15_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram232_left 0 0 0 5 (183611521031369) false).map Grid.toRows)
private def box30328_15_gram233_left : Option (Grid 12) := box30328_15_gram233_leftRows.map Grid.ofRows
private theorem box30328_15_gram233_left_eq : splitChild? row30328Orientation.signs box30328_15_gram232_left 0 0 0 5 (183611521031369) false = box30328_15_gram233_left := by decide +kernel

private def box30328_15_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram232_left 0 0 0 5 (183611521031369) true).map Grid.toRows)
private def box30328_15_gram233_right : Option (Grid 12) := box30328_15_gram233_rightRows.map Grid.ofRows
private theorem box30328_15_gram233_right_eq : splitChild? row30328Orientation.signs box30328_15_gram232_left 0 0 0 5 (183611521031369) true = box30328_15_gram233_right := by decide +kernel

private def box30328_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram233_left.bind (run row30328Orientation.signs 2 0x61206052))).map Grid.toRows)
private def box30328_15_gram234_run0 : Option (Grid 12) := box30328_15_gram234_run0Rows.map Grid.ofRows
private theorem box30328_15_gram234_run0_eq : (box30328_15_gram233_left.bind (run row30328Orientation.signs 2 0x61206052)) = box30328_15_gram234_run0 := by decide +kernel

private theorem box30328_15_gram234_run : box30328_15_gram233_left.bind (run row30328Orientation.signs 2 0x61206052) = box30328_15_gram234_run0 :=
  box30328_15_gram234_run0_eq

private def box30328_15_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram234_run0 0 0 0 7 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram234_left : Option (Grid 12) := box30328_15_gram234_leftRows.map Grid.ofRows
private theorem box30328_15_gram234_left_eq : splitChild? row30328Orientation.signs box30328_15_gram234_run0 0 0 0 7 (91084123580941) false = box30328_15_gram234_left := by decide +kernel

private def box30328_15_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram234_run0 0 0 0 7 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram234_right : Option (Grid 12) := box30328_15_gram234_rightRows.map Grid.ofRows
private theorem box30328_15_gram234_right_eq : splitChild? row30328Orientation.signs box30328_15_gram234_run0 0 0 0 7 (91084123580941) true = box30328_15_gram234_right := by decide +kernel

private theorem box30328_15_gram235_run : box30328_15_gram234_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram234_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram234_left

private def box30328_15_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram234_left 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram235_left : Option (Grid 12) := box30328_15_gram235_leftRows.map Grid.ofRows
private theorem box30328_15_gram235_left_eq : splitChild? row30328Orientation.signs box30328_15_gram234_left 0 0 5 7 (-185025801520688) false = box30328_15_gram235_left := by decide +kernel

private def box30328_15_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram234_left 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram235_right : Option (Grid 12) := box30328_15_gram235_rightRows.map Grid.ofRows
private theorem box30328_15_gram235_right_eq : splitChild? row30328Orientation.signs box30328_15_gram234_left 0 0 5 7 (-185025801520688) true = box30328_15_gram235_right := by decide +kernel

private def box30328_15_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram235_left.bind (run row30328Orientation.signs 16 0x823072b571a5a1b0b2a0a8b5a0b5b0a5ba75b075a07580738753537032707250))).map Grid.toRows)
private def box30328_15_gram236_run0 : Option (Grid 12) := box30328_15_gram236_run0Rows.map Grid.ofRows
private theorem box30328_15_gram236_run0_eq : (box30328_15_gram235_left.bind (run row30328Orientation.signs 16 0x823072b571a5a1b0b2a0a8b5a0b5b0a5ba75b075a07580738753537032707250)) = box30328_15_gram236_run0 := by decide +kernel

private theorem box30328_15_gram236_run : box30328_15_gram235_left.bind (run row30328Orientation.signs 16 0x823072b571a5a1b0b2a0a8b5a0b5b0a5ba75b075a07580738753537032707250) = box30328_15_gram236_run0 :=
  box30328_15_gram236_run0_eq

private def box30328_15_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram236_run0 0 0 0 5 (172045596350065) false).map Grid.toRows)
private def box30328_15_gram236_left : Option (Grid 12) := box30328_15_gram236_leftRows.map Grid.ofRows
private theorem box30328_15_gram236_left_eq : splitChild? row30328Orientation.signs box30328_15_gram236_run0 0 0 0 5 (172045596350065) false = box30328_15_gram236_left := by decide +kernel

private def box30328_15_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram236_run0 0 0 0 5 (172045596350065) true).map Grid.toRows)
private def box30328_15_gram236_right : Option (Grid 12) := box30328_15_gram236_rightRows.map Grid.ofRows
private theorem box30328_15_gram236_right_eq : splitChild? row30328Orientation.signs box30328_15_gram236_run0 0 0 0 5 (172045596350065) true = box30328_15_gram236_right := by decide +kernel

private def box30328_15_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram236_left.bind (run row30328Orientation.signs 32 0x61a99184987291728172a6b08750873082b6865397a2b052805263b882b692a6a2b58653825365b2b2a032a0867063b8867380738753531063b853b7317031b7a2b5b1a5a6b0a1b0b2a0b370b3a0a370b0a586b1a051ba21a1b082a06370a0b5b0a5a853a672637261726072b052b271a0513270725071502150))).map Grid.toRows)
private def box30328_15_gram237_run0 : Option (Grid 12) := box30328_15_gram237_run0Rows.map Grid.ofRows
private theorem box30328_15_gram237_run0_eq : (box30328_15_gram236_left.bind (run row30328Orientation.signs 32 0x61a99184987291728172a6b08750873082b6865397a2b052805263b882b692a6a2b58653825365b2b2a032a0867063b8867380738753531063b853b7317031b7a2b5b1a5a6b0a1b0b2a0b370b3a0a370b0a586b1a051ba21a1b082a06370a0b5b0a5a853a672637261726072b052b271a0513270725071502150)) = box30328_15_gram237_run0 := by decide +kernel

private def box30328_15_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram237_run0.bind (run row30328Orientation.signs 29 0x61a99184987291728172a6b08750873082b6865397a2b052805263b882b692a6a2b58653825365b2b2a032a0867063b8867380738753531063b8))).map Grid.toRows)
private def box30328_15_gram237_run32 : Option (Grid 12) := box30328_15_gram237_run32Rows.map Grid.ofRows
private theorem box30328_15_gram237_run32_eq : (box30328_15_gram237_run0.bind (run row30328Orientation.signs 29 0x61a99184987291728172a6b08750873082b6865397a2b052805263b882b692a6a2b58653825365b2b2a032a0867063b8867380738753531063b8)) = box30328_15_gram237_run32 := by decide +kernel

private theorem box30328_15_gram237_run : box30328_15_gram236_left.bind (run row30328Orientation.signs 61 0x61a99184987291728172a6b08750873082b6865397a2b052805263b882b692a6a2b58653825365b2b2a032a0867063b8867380738753531063b853b7317031b7a2b5b1a5a6b0a1b0b2a0b370b3a0a370b0a586b1a051ba21a1b082a06370a0b5b0a5a853a672637261726072b052b271a0513270725071502150) = box30328_15_gram237_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x61a99184987291728172a6b08750873082b6865397a2b052805263b882b692a6a2b58653825365b2b2a032a0867063b8867380738753531063b853b7317031b7a2b5b1a5a6b0a1b0b2a0b370b3a0a370b0a586b1a051ba21a1b082a06370a0b5b0a5a853a672637261726072b052b271a0513270725071502150 box30328_15_gram237_run0_eq (box30328_15_gram237_run32_eq)

def box30328_15_gram237 : Tree 12 := .close 61 0x61a99184987291728172a6b08750873082b6865397a2b052805263b882b692a6a2b58653825365b2b2a032a0867063b8867380738753531063b853b7317031b7a2b5b1a5a6b0a1b0b2a0b370b3a0a370b0a586b1a051ba21a1b082a06370a0b5b0a5a853a672637261726072b052b271a0513270725071502150
private theorem box30328_15_gram237_checked : box30328_15_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram236_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram237_run (by decide +kernel)

private def box30328_15_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram236_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_15_gram238_run0 : Option (Grid 12) := box30328_15_gram238_run0Rows.map Grid.ofRows
private theorem box30328_15_gram238_run0_eq : (box30328_15_gram236_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_15_gram238_run0 := by decide +kernel

private theorem box30328_15_gram238_run : box30328_15_gram236_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_15_gram238_run0 :=
  box30328_15_gram238_run0_eq

def box30328_15_gram238 : Tree 12 := .close 1 0x7150
private theorem box30328_15_gram238_checked : box30328_15_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram236_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram238_run (by decide +kernel)

def box30328_15_gram236 : Tree 12 := .split 16 0x823072b571a5a1b0b2a0a8b5a0b5b0a5ba75b075a07580738753537032707250 0 5 (172045596350065) box30328_15_gram237 box30328_15_gram238
private theorem box30328_15_gram236_checked : box30328_15_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram235_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram236_run box30328_15_gram236_left_eq box30328_15_gram236_right_eq box30328_15_gram237_checked box30328_15_gram238_checked

private def box30328_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram235_right.bind (run row30328Orientation.signs 32 0x72a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b0a5b05274b1a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram239_run0 : Option (Grid 12) := box30328_15_gram239_run0Rows.map Grid.ofRows
private theorem box30328_15_gram239_run0_eq : (box30328_15_gram235_right.bind (run row30328Orientation.signs 32 0x72a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b0a5b05274b1a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_15_gram239_run0 := by decide +kernel

private def box30328_15_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram239_run0.bind (run row30328Orientation.signs 2 0x72a072b5))).map Grid.toRows)
private def box30328_15_gram239_run32 : Option (Grid 12) := box30328_15_gram239_run32Rows.map Grid.ofRows
private theorem box30328_15_gram239_run32_eq : (box30328_15_gram239_run0.bind (run row30328Orientation.signs 2 0x72a072b5)) = box30328_15_gram239_run32 := by decide +kernel

private theorem box30328_15_gram239_run : box30328_15_gram235_right.bind (run row30328Orientation.signs 34 0x72a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b0a5b05274b1a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_15_gram239_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x72a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b0a5b05274b1a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_15_gram239_run0_eq (box30328_15_gram239_run32_eq)

private def box30328_15_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram239_run32 0 0 0 5 (172045596350065) false).map Grid.toRows)
private def box30328_15_gram239_left : Option (Grid 12) := box30328_15_gram239_leftRows.map Grid.ofRows
private theorem box30328_15_gram239_left_eq : splitChild? row30328Orientation.signs box30328_15_gram239_run32 0 0 0 5 (172045596350065) false = box30328_15_gram239_left := by decide +kernel

private def box30328_15_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram239_run32 0 0 0 5 (172045596350065) true).map Grid.toRows)
private def box30328_15_gram239_right : Option (Grid 12) := box30328_15_gram239_rightRows.map Grid.ofRows
private theorem box30328_15_gram239_right_eq : splitChild? row30328Orientation.signs box30328_15_gram239_run32 0 0 0 5 (172045596350065) true = box30328_15_gram239_right := by decide +kernel

private def box30328_15_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram239_left.bind (run row30328Orientation.signs 32 0x619491849872917281728732647132a07480873061a982b691847483807397a28672a372a17291728172617287628052873243b882b686738753a253825397a272a032a063b853b792a6867382738753a37232a0b3706370531063b8a372a0726072b05286b1b271b071a051a6b071b0b3a072a032a03170a672a372a17261723172a0726072b052b271b071a051ba2171b072a032a0a372a172a072b052b271b071a051a1b071b072a032a0a0b5b0a5a372b052a0514051a1b0b2a032702150))).map Grid.toRows)
private def box30328_15_gram240_run0 : Option (Grid 12) := box30328_15_gram240_run0Rows.map Grid.ofRows
private theorem box30328_15_gram240_run0_eq : (box30328_15_gram239_left.bind (run row30328Orientation.signs 32 0x619491849872917281728732647132a07480873061a982b691847483807397a28672a372a17291728172617287628052873243b882b686738753a253825397a272a032a063b853b792a6867382738753a37232a0b3706370531063b8a372a0726072b05286b1b271b071a051a6b071b0b3a072a032a03170a672a372a17261723172a0726072b052b271b071a051ba2171b072a032a0a372a172a072b052b271b071a051a1b071b072a032a0a0b5b0a5a372b052a0514051a1b0b2a032702150)) = box30328_15_gram240_run0 := by decide +kernel

private def box30328_15_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram240_run0.bind (run row30328Orientation.signs 32 0x619491849872917281728732647132a07480873061a982b691847483807397a28672a372a17291728172617287628052873243b882b686738753a253825397a272a032a063b853b792a6867382738753a37232a0b3706370531063b8a372a0726072b05286b1b271b071a051a6b071b0b3a072a032a03170a672a372a1726172))).map Grid.toRows)
private def box30328_15_gram240_run32 : Option (Grid 12) := box30328_15_gram240_run32Rows.map Grid.ofRows
private theorem box30328_15_gram240_run32_eq : (box30328_15_gram240_run0.bind (run row30328Orientation.signs 32 0x619491849872917281728732647132a07480873061a982b691847483807397a28672a372a17291728172617287628052873243b882b686738753a253825397a272a032a063b853b792a6867382738753a37232a0b3706370531063b8a372a0726072b05286b1b271b071a051a6b071b0b3a072a032a03170a672a372a1726172)) = box30328_15_gram240_run32 := by decide +kernel

private def box30328_15_gram240_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram240_run32.bind (run row30328Orientation.signs 32 0x619491849872917281728732647132a07480873061a982b691847483807397a28672a372a17291728172617287628052873243b882b686738753a253825397a2))).map Grid.toRows)
private def box30328_15_gram240_run64 : Option (Grid 12) := box30328_15_gram240_run64Rows.map Grid.ofRows
private theorem box30328_15_gram240_run64_eq : (box30328_15_gram240_run32.bind (run row30328Orientation.signs 32 0x619491849872917281728732647132a07480873061a982b691847483807397a28672a372a17291728172617287628052873243b882b686738753a253825397a2)) = box30328_15_gram240_run64 := by decide +kernel

private theorem box30328_15_gram240_run : box30328_15_gram239_left.bind (run row30328Orientation.signs 96 0x619491849872917281728732647132a07480873061a982b691847483807397a28672a372a17291728172617287628052873243b882b686738753a253825397a272a032a063b853b792a6867382738753a37232a0b3706370531063b8a372a0726072b05286b1b271b071a051a6b071b0b3a072a032a03170a672a372a17261723172a0726072b052b271b071a051ba2171b072a032a0a372a172a072b052b271b071a051a1b071b072a032a0a0b5b0a5a372b052a0514051a1b0b2a032702150) = box30328_15_gram240_run64 :=
  run_from_eq row30328Orientation.signs 32 64 0x619491849872917281728732647132a07480873061a982b691847483807397a28672a372a17291728172617287628052873243b882b686738753a253825397a272a032a063b853b792a6867382738753a37232a0b3706370531063b8a372a0726072b05286b1b271b071a051a6b071b0b3a072a032a03170a672a372a17261723172a0726072b052b271b071a051ba2171b072a032a0a372a172a072b052b271b071a051a1b071b072a032a0a0b5b0a5a372b052a0514051a1b0b2a032702150 box30328_15_gram240_run0_eq (run_from_eq row30328Orientation.signs 32 32 0x619491849872917281728732647132a07480873061a982b691847483807397a28672a372a17291728172617287628052873243b882b686738753a253825397a272a032a063b853b792a6867382738753a37232a0b3706370531063b8a372a0726072b05286b1b271b071a051a6b071b0b3a072a032a03170a672a372a1726172 box30328_15_gram240_run32_eq (box30328_15_gram240_run64_eq))

def box30328_15_gram240 : Tree 12 := .close 96 0x619491849872917281728732647132a07480873061a982b691847483807397a28672a372a17291728172617287628052873243b882b686738753a253825397a272a032a063b853b792a6867382738753a37232a0b3706370531063b8a372a0726072b05286b1b271b071a051a6b071b0b3a072a032a03170a672a372a17261723172a0726072b052b271b071a051ba2171b072a032a0a372a172a072b052b271b071a051a1b071b072a032a0a0b5b0a5a372b052a0514051a1b0b2a032702150
private theorem box30328_15_gram240_checked : box30328_15_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram239_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram240_run (by decide +kernel)

private def box30328_15_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram239_right.bind (run row30328Orientation.signs 32 0xb1a58073a8538753317272a032a05310a8b7a2b5a3723172a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a3726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5a372b052a051ba2187b0a1b0b2a072a08230a2b5a0b5b1a5b0a58073b052a051ba2187b0a1b0b2a0a0b5b0a5b052b271a051a1b071b0537032702150))).map Grid.toRows)
private def box30328_15_gram241_run0 : Option (Grid 12) := box30328_15_gram241_run0Rows.map Grid.ofRows
private theorem box30328_15_gram241_run0_eq : (box30328_15_gram239_right.bind (run row30328Orientation.signs 32 0xb1a58073a8538753317272a032a05310a8b7a2b5a3723172a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a3726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5a372b052a051ba2187b0a1b0b2a072a08230a2b5a0b5b1a5b0a58073b052a051ba2187b0a1b0b2a0a0b5b0a5b052b271a051a1b071b0537032702150)) = box30328_15_gram241_run0 := by decide +kernel

private def box30328_15_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram241_run0.bind (run row30328Orientation.signs 32 0xb1a58073a8538753317272a032a05310a8b7a2b5a3723172a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a3726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5))).map Grid.toRows)
private def box30328_15_gram241_run32 : Option (Grid 12) := box30328_15_gram241_run32Rows.map Grid.ofRows
private theorem box30328_15_gram241_run32_eq : (box30328_15_gram241_run0.bind (run row30328Orientation.signs 32 0xb1a58073a8538753317272a032a05310a8b7a2b5a3723172a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a3726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5)) = box30328_15_gram241_run32 := by decide +kernel

private def box30328_15_gram241_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram241_run32.bind (run row30328Orientation.signs 25 0xb1a58073a8538753317272a032a05310a8b7a2b5a3723172a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a3726072))).map Grid.toRows)
private def box30328_15_gram241_run64 : Option (Grid 12) := box30328_15_gram241_run64Rows.map Grid.ofRows
private theorem box30328_15_gram241_run64_eq : (box30328_15_gram241_run32.bind (run row30328Orientation.signs 25 0xb1a58073a8538753317272a032a05310a8b7a2b5a3723172a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a3726072)) = box30328_15_gram241_run64 := by decide +kernel

private theorem box30328_15_gram241_run : box30328_15_gram239_right.bind (run row30328Orientation.signs 89 0xb1a58073a8538753317272a032a05310a8b7a2b5a3723172a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a3726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5a372b052a051ba2187b0a1b0b2a072a08230a2b5a0b5b1a5b0a58073b052a051ba2187b0a1b0b2a0a0b5b0a5b052b271a051a1b071b0537032702150) = box30328_15_gram241_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0xb1a58073a8538753317272a032a05310a8b7a2b5a3723172a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a3726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5a372b052a051ba2187b0a1b0b2a072a08230a2b5a0b5b1a5b0a58073b052a051ba2187b0a1b0b2a0a0b5b0a5b052b271a051a1b071b0537032702150 box30328_15_gram241_run0_eq (run_from_eq row30328Orientation.signs 32 25 0xb1a58073a8538753317272a032a05310a8b7a2b5a3723172a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a3726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5 box30328_15_gram241_run32_eq (box30328_15_gram241_run64_eq))

private def box30328_15_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram241_run64 0 0 0 7 (79518198899637) false).map Grid.toRows)
private def box30328_15_gram241_left : Option (Grid 12) := box30328_15_gram241_leftRows.map Grid.ofRows
private theorem box30328_15_gram241_left_eq : splitChild? row30328Orientation.signs box30328_15_gram241_run64 0 0 0 7 (79518198899637) false = box30328_15_gram241_left := by decide +kernel

private def box30328_15_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram241_run64 0 0 0 7 (79518198899637) true).map Grid.toRows)
private def box30328_15_gram241_right : Option (Grid 12) := box30328_15_gram241_rightRows.map Grid.ofRows
private theorem box30328_15_gram241_right_eq : splitChild? row30328Orientation.signs box30328_15_gram241_run64 0 0 0 7 (79518198899637) true = box30328_15_gram241_right := by decide +kernel

private def box30328_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram241_left.bind (run row30328Orientation.signs 32 0x85638653538265728532653263707630321063b882b686738753825382a0b370637032703170b310531063b8a2b586738073a8538753a372a0726072b271b071a051a1b071b072a0637053703170b3105310))).map Grid.toRows)
private def box30328_15_gram242_run0 : Option (Grid 12) := box30328_15_gram242_run0Rows.map Grid.ofRows
private theorem box30328_15_gram242_run0_eq : (box30328_15_gram241_left.bind (run row30328Orientation.signs 32 0x85638653538265728532653263707630321063b882b686738753825382a0b370637032703170b310531063b8a2b586738073a8538753a372a0726072b271b071a051a1b071b072a0637053703170b3105310)) = box30328_15_gram242_run0 := by decide +kernel

private def box30328_15_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram242_run0.bind (run row30328Orientation.signs 9 0x856386535382657285326532637076303210))).map Grid.toRows)
private def box30328_15_gram242_run32 : Option (Grid 12) := box30328_15_gram242_run32Rows.map Grid.ofRows
private theorem box30328_15_gram242_run32_eq : (box30328_15_gram242_run0.bind (run row30328Orientation.signs 9 0x856386535382657285326532637076303210)) = box30328_15_gram242_run32 := by decide +kernel

private theorem box30328_15_gram242_run : box30328_15_gram241_left.bind (run row30328Orientation.signs 41 0x85638653538265728532653263707630321063b882b686738753825382a0b370637032703170b310531063b8a2b586738073a8538753a372a0726072b271b071a051a1b071b072a0637053703170b3105310) = box30328_15_gram242_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x85638653538265728532653263707630321063b882b686738753825382a0b370637032703170b310531063b8a2b586738073a8538753a372a0726072b271b071a051a1b071b072a0637053703170b3105310 box30328_15_gram242_run0_eq (box30328_15_gram242_run32_eq)

def box30328_15_gram242 : Tree 12 := .close 41 0x85638653538265728532653263707630321063b882b686738753825382a0b370637032703170b310531063b8a2b586738073a8538753a372a0726072b271b071a051a1b071b072a0637053703170b3105310
private theorem box30328_15_gram242_checked : box30328_15_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram241_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram242_run (by decide +kernel)

private def box30328_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram241_right.bind (run row30328Orientation.signs 23 0x80528532852082b680b6807387538653825365326520531063b88673875382a0b37063705370327031707250b310))).map Grid.toRows)
private def box30328_15_gram243_run0 : Option (Grid 12) := box30328_15_gram243_run0Rows.map Grid.ofRows
private theorem box30328_15_gram243_run0_eq : (box30328_15_gram241_right.bind (run row30328Orientation.signs 23 0x80528532852082b680b6807387538653825365326520531063b88673875382a0b37063705370327031707250b310)) = box30328_15_gram243_run0 := by decide +kernel

private theorem box30328_15_gram243_run : box30328_15_gram241_right.bind (run row30328Orientation.signs 23 0x80528532852082b680b6807387538653825365326520531063b88673875382a0b37063705370327031707250b310) = box30328_15_gram243_run0 :=
  box30328_15_gram243_run0_eq

def box30328_15_gram243 : Tree 12 := .close 23 0x80528532852082b680b6807387538653825365326520531063b88673875382a0b37063705370327031707250b310
private theorem box30328_15_gram243_checked : box30328_15_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram241_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram243_run (by decide +kernel)

def box30328_15_gram241 : Tree 12 := .split 89 0xb1a58073a8538753317272a032a05310a8b7a2b5a3723172a051ba21a1b071b0b2a072a032a0a2b5a0b5b1a5b0a5a3726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5a372b052a051ba2187b0a1b0b2a072a08230a2b5a0b5b1a5b0a58073b052a051ba2187b0a1b0b2a0a0b5b0a5b052b271a051a1b071b0537032702150 0 7 (79518198899637) box30328_15_gram242 box30328_15_gram243
private theorem box30328_15_gram241_checked : box30328_15_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram239_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram241_run box30328_15_gram241_left_eq box30328_15_gram241_right_eq box30328_15_gram242_checked box30328_15_gram243_checked

def box30328_15_gram239 : Tree 12 := .split 34 0x72a072b571a5b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b0a5b05274b1a051a1b0b2a0a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (172045596350065) box30328_15_gram240 box30328_15_gram241
private theorem box30328_15_gram239_checked : box30328_15_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram235_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram239_run box30328_15_gram239_left_eq box30328_15_gram239_right_eq box30328_15_gram240_checked box30328_15_gram241_checked

def box30328_15_gram235 : Tree 12 := .split 0 0x0 5 7 (-185025801520688) box30328_15_gram236 box30328_15_gram239
private theorem box30328_15_gram235_checked : box30328_15_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram234_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram235_run box30328_15_gram235_left_eq box30328_15_gram235_right_eq box30328_15_gram236_checked box30328_15_gram239_checked

private def box30328_15_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram234_right.bind (run row30328Orientation.signs 2 0x72507230))).map Grid.toRows)
private def box30328_15_gram244_run0 : Option (Grid 12) := box30328_15_gram244_run0Rows.map Grid.ofRows
private theorem box30328_15_gram244_run0_eq : (box30328_15_gram234_right.bind (run row30328Orientation.signs 2 0x72507230)) = box30328_15_gram244_run0 := by decide +kernel

private theorem box30328_15_gram244_run : box30328_15_gram234_right.bind (run row30328Orientation.signs 2 0x72507230) = box30328_15_gram244_run0 :=
  box30328_15_gram244_run0_eq

private def box30328_15_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram244_run0 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram244_left : Option (Grid 12) := box30328_15_gram244_leftRows.map Grid.ofRows
private theorem box30328_15_gram244_left_eq : splitChild? row30328Orientation.signs box30328_15_gram244_run0 0 0 5 7 (-185025801520688) false = box30328_15_gram244_left := by decide +kernel

private def box30328_15_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram244_run0 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram244_right : Option (Grid 12) := box30328_15_gram244_rightRows.map Grid.ofRows
private theorem box30328_15_gram244_right_eq : splitChild? row30328Orientation.signs box30328_15_gram244_run0 0 0 5 7 (-185025801520688) true = box30328_15_gram244_right := by decide +kernel

private def box30328_15_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram244_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_15_gram245_run0 : Option (Grid 12) := box30328_15_gram245_run0Rows.map Grid.ofRows
private theorem box30328_15_gram245_run0_eq : (box30328_15_gram244_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_15_gram245_run0 := by decide +kernel

private theorem box30328_15_gram245_run : box30328_15_gram244_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_15_gram245_run0 :=
  box30328_15_gram245_run0_eq

def box30328_15_gram245 : Tree 12 := .close 1 0x7150
private theorem box30328_15_gram245_checked : box30328_15_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram244_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram245_run (by decide +kernel)

private def box30328_15_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram244_right.bind (run row30328Orientation.signs 3 0x63723270ba75))).map Grid.toRows)
private def box30328_15_gram246_run0 : Option (Grid 12) := box30328_15_gram246_run0Rows.map Grid.ofRows
private theorem box30328_15_gram246_run0_eq : (box30328_15_gram244_right.bind (run row30328Orientation.signs 3 0x63723270ba75)) = box30328_15_gram246_run0 := by decide +kernel

private theorem box30328_15_gram246_run : box30328_15_gram244_right.bind (run row30328Orientation.signs 3 0x63723270ba75) = box30328_15_gram246_run0 :=
  box30328_15_gram246_run0_eq

private def box30328_15_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram246_run0 0 0 0 5 (172045596350065) false).map Grid.toRows)
private def box30328_15_gram246_left : Option (Grid 12) := box30328_15_gram246_leftRows.map Grid.ofRows
private theorem box30328_15_gram246_left_eq : splitChild? row30328Orientation.signs box30328_15_gram246_run0 0 0 0 5 (172045596350065) false = box30328_15_gram246_left := by decide +kernel

private def box30328_15_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram246_run0 0 0 0 5 (172045596350065) true).map Grid.toRows)
private def box30328_15_gram246_right : Option (Grid 12) := box30328_15_gram246_rightRows.map Grid.ofRows
private theorem box30328_15_gram246_right_eq : splitChild? row30328Orientation.signs box30328_15_gram246_run0 0 0 0 5 (172045596350065) true = box30328_15_gram246_right := by decide +kernel

private def box30328_15_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram246_left.bind (run row30328Orientation.signs 32 0xa8533172b3a032a0a37232a0a8b7a37232a072b5a0b571a5b0a58073a372b052a05187b0a1b0b2a072b5b0a5a051a1b08230a0b5b0a580738753b052b27153703270725071502150))).map Grid.toRows)
private def box30328_15_gram247_run0 : Option (Grid 12) := box30328_15_gram247_run0Rows.map Grid.ofRows
private theorem box30328_15_gram247_run0_eq : (box30328_15_gram246_left.bind (run row30328Orientation.signs 32 0xa8533172b3a032a0a37232a0a8b7a37232a072b5a0b571a5b0a58073a372b052a05187b0a1b0b2a072b5b0a5a051a1b08230a0b5b0a580738753b052b27153703270725071502150)) = box30328_15_gram247_run0 := by decide +kernel

private def box30328_15_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram247_run0.bind (run row30328Orientation.signs 4 0xa8533172b3a032a0))).map Grid.toRows)
private def box30328_15_gram247_run32 : Option (Grid 12) := box30328_15_gram247_run32Rows.map Grid.ofRows
private theorem box30328_15_gram247_run32_eq : (box30328_15_gram247_run0.bind (run row30328Orientation.signs 4 0xa8533172b3a032a0)) = box30328_15_gram247_run32 := by decide +kernel

private theorem box30328_15_gram247_run : box30328_15_gram246_left.bind (run row30328Orientation.signs 36 0xa8533172b3a032a0a37232a0a8b7a37232a072b5a0b571a5b0a58073a372b052a05187b0a1b0b2a072b5b0a5a051a1b08230a0b5b0a580738753b052b27153703270725071502150) = box30328_15_gram247_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0xa8533172b3a032a0a37232a0a8b7a37232a072b5a0b571a5b0a58073a372b052a05187b0a1b0b2a072b5b0a5a051a1b08230a0b5b0a580738753b052b27153703270725071502150 box30328_15_gram247_run0_eq (box30328_15_gram247_run32_eq)

private def box30328_15_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram247_run32 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram247_left : Option (Grid 12) := box30328_15_gram247_leftRows.map Grid.ofRows
private theorem box30328_15_gram247_left_eq : splitChild? row30328Orientation.signs box30328_15_gram247_run32 0 0 0 7 (102650048262244) false = box30328_15_gram247_left := by decide +kernel

private def box30328_15_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram247_run32 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram247_right : Option (Grid 12) := box30328_15_gram247_rightRows.map Grid.ofRows
private theorem box30328_15_gram247_right_eq : splitChild? row30328Orientation.signs box30328_15_gram247_run32 0 0 0 7 (102650048262244) true = box30328_15_gram247_right := by decide +kernel

private def box30328_15_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram247_left.bind (run row30328Orientation.signs 23 0x852082b6867380738762805263b882b68253867063705310321053b780738753607282a0b3705370317072507150))).map Grid.toRows)
private def box30328_15_gram248_run0 : Option (Grid 12) := box30328_15_gram248_run0Rows.map Grid.ofRows
private theorem box30328_15_gram248_run0_eq : (box30328_15_gram247_left.bind (run row30328Orientation.signs 23 0x852082b6867380738762805263b882b68253867063705310321053b780738753607282a0b3705370317072507150)) = box30328_15_gram248_run0 := by decide +kernel

private theorem box30328_15_gram248_run : box30328_15_gram247_left.bind (run row30328Orientation.signs 23 0x852082b6867380738762805263b882b68253867063705310321053b780738753607282a0b3705370317072507150) = box30328_15_gram248_run0 :=
  box30328_15_gram248_run0_eq

def box30328_15_gram248 : Tree 12 := .close 23 0x852082b6867380738762805263b882b68253867063705310321053b780738753607282a0b3705370317072507150
private theorem box30328_15_gram248_checked : box30328_15_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram247_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram248_run (by decide +kernel)

private def box30328_15_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram247_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_15_gram249_run0 : Option (Grid 12) := box30328_15_gram249_run0Rows.map Grid.ofRows
private theorem box30328_15_gram249_run0_eq : (box30328_15_gram247_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_15_gram249_run0 := by decide +kernel

private theorem box30328_15_gram249_run : box30328_15_gram247_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_15_gram249_run0 :=
  box30328_15_gram249_run0_eq

def box30328_15_gram249 : Tree 12 := .close 1 0x7150
private theorem box30328_15_gram249_checked : box30328_15_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram247_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram249_run (by decide +kernel)

def box30328_15_gram247 : Tree 12 := .split 36 0xa8533172b3a032a0a37232a0a8b7a37232a072b5a0b571a5b0a58073a372b052a05187b0a1b0b2a072b5b0a5a051a1b08230a0b5b0a580738753b052b27153703270725071502150 0 7 (102650048262244) box30328_15_gram248 box30328_15_gram249
private theorem box30328_15_gram247_checked : box30328_15_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram246_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram247_run box30328_15_gram247_left_eq box30328_15_gram247_right_eq box30328_15_gram248_checked box30328_15_gram249_checked

private def box30328_15_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram246_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_15_gram250_run0 : Option (Grid 12) := box30328_15_gram250_run0Rows.map Grid.ofRows
private theorem box30328_15_gram250_run0_eq : (box30328_15_gram246_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_15_gram250_run0 := by decide +kernel

private theorem box30328_15_gram250_run : box30328_15_gram246_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_15_gram250_run0 :=
  box30328_15_gram250_run0_eq

def box30328_15_gram250 : Tree 12 := .close 1 0x7150
private theorem box30328_15_gram250_checked : box30328_15_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram246_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram250_run (by decide +kernel)

def box30328_15_gram246 : Tree 12 := .split 3 0x63723270ba75 0 5 (172045596350065) box30328_15_gram247 box30328_15_gram250
private theorem box30328_15_gram246_checked : box30328_15_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram244_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram246_run box30328_15_gram246_left_eq box30328_15_gram246_right_eq box30328_15_gram247_checked box30328_15_gram250_checked

def box30328_15_gram244 : Tree 12 := .split 2 0x72507230 5 7 (-185025801520688) box30328_15_gram245 box30328_15_gram246
private theorem box30328_15_gram244_checked : box30328_15_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram234_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram244_run box30328_15_gram244_left_eq box30328_15_gram244_right_eq box30328_15_gram245_checked box30328_15_gram246_checked

def box30328_15_gram234 : Tree 12 := .split 2 0x61206052 0 7 (91084123580941) box30328_15_gram235 box30328_15_gram244
private theorem box30328_15_gram234_checked : box30328_15_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram233_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram234_run box30328_15_gram234_left_eq box30328_15_gram234_right_eq box30328_15_gram235_checked box30328_15_gram244_checked

private def box30328_15_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram233_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_15_gram251_run0 : Option (Grid 12) := box30328_15_gram251_run0Rows.map Grid.ofRows
private theorem box30328_15_gram251_run0_eq : (box30328_15_gram233_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_15_gram251_run0 := by decide +kernel

private theorem box30328_15_gram251_run : box30328_15_gram233_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_15_gram251_run0 :=
  box30328_15_gram251_run0_eq

def box30328_15_gram251 : Tree 12 := .close 1 0x7150
private theorem box30328_15_gram251_checked : box30328_15_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram233_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram251_run (by decide +kernel)

def box30328_15_gram233 : Tree 12 := .split 0 0x0 0 5 (183611521031369) box30328_15_gram234 box30328_15_gram251
theorem box30328_15_gram233_checked : box30328_15_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram232_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram233_run box30328_15_gram233_left_eq box30328_15_gram233_right_eq box30328_15_gram234_checked box30328_15_gram251_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
