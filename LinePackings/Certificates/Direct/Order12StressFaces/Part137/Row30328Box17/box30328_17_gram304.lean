module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box17.Bounds

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_17_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram288_right.bind (run row30328Orientation.signs 3 0xa0b5b0a5a073))).map Grid.toRows)
private def box30328_17_gram304_run0 : Option (Grid 12) := box30328_17_gram304_run0Rows.map Grid.ofRows
private theorem box30328_17_gram304_run0_eq : (box30328_17_gram288_right.bind (run row30328Orientation.signs 3 0xa0b5b0a5a073)) = box30328_17_gram304_run0 := by decide +kernel

private theorem box30328_17_gram304_run : box30328_17_gram288_right.bind (run row30328Orientation.signs 3 0xa0b5b0a5a073) = box30328_17_gram304_run0 :=
  box30328_17_gram304_run0_eq

private def box30328_17_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram304_run0 0 0 5 7 (-142641634079700) false).map Grid.toRows)
private def box30328_17_gram304_left : Option (Grid 12) := box30328_17_gram304_leftRows.map Grid.ofRows
private theorem box30328_17_gram304_left_eq : splitChild? row30328Orientation.signs box30328_17_gram304_run0 0 0 5 7 (-142641634079700) false = box30328_17_gram304_left := by decide +kernel

private def box30328_17_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram304_run0 0 0 5 7 (-142641634079700) true).map Grid.toRows)
private def box30328_17_gram304_right : Option (Grid 12) := box30328_17_gram304_rightRows.map Grid.ofRows
private theorem box30328_17_gram304_right_eq : splitChild? row30328Orientation.signs box30328_17_gram304_run0 0 0 5 7 (-142641634079700) true = box30328_17_gram304_right := by decide +kernel

private def box30328_17_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram304_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_17_gram305_run0 : Option (Grid 12) := box30328_17_gram305_run0Rows.map Grid.ofRows
private theorem box30328_17_gram305_run0_eq : (box30328_17_gram304_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_17_gram305_run0 := by decide +kernel

private theorem box30328_17_gram305_run : box30328_17_gram304_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_17_gram305_run0 :=
  box30328_17_gram305_run0_eq

def box30328_17_gram305 : Tree 12 := .close 1 0x7150
private theorem box30328_17_gram305_checked : box30328_17_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram304_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram305_run (by decide +kernel)

private def box30328_17_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram304_right.bind (run row30328Orientation.signs 27 0x63b8b376a2b58670637080736072b3a772b56372b05287b0b2a072a03270a8b7a2b572b5a0b5b0a587b0b2a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_17_gram306_run0 : Option (Grid 12) := box30328_17_gram306_run0Rows.map Grid.ofRows
private theorem box30328_17_gram306_run0_eq : (box30328_17_gram304_right.bind (run row30328Orientation.signs 27 0x63b8b376a2b58670637080736072b3a772b56372b05287b0b2a072a03270a8b7a2b572b5a0b5b0a587b0b2a0b0a7a0b5b0a5ba75b075)) = box30328_17_gram306_run0 := by decide +kernel

private theorem box30328_17_gram306_run : box30328_17_gram304_right.bind (run row30328Orientation.signs 27 0x63b8b376a2b58670637080736072b3a772b56372b05287b0b2a072a03270a8b7a2b572b5a0b5b0a587b0b2a0b0a7a0b5b0a5ba75b075) = box30328_17_gram306_run0 :=
  box30328_17_gram306_run0_eq

private def box30328_17_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram306_run0 0 0 0 5 (195591629543831) false).map Grid.toRows)
private def box30328_17_gram306_left : Option (Grid 12) := box30328_17_gram306_leftRows.map Grid.ofRows
private theorem box30328_17_gram306_left_eq : splitChild? row30328Orientation.signs box30328_17_gram306_run0 0 0 0 5 (195591629543831) false = box30328_17_gram306_left := by decide +kernel

private def box30328_17_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram306_run0 0 0 0 5 (195591629543831) true).map Grid.toRows)
private def box30328_17_gram306_right : Option (Grid 12) := box30328_17_gram306_rightRows.map Grid.ofRows
private theorem box30328_17_gram306_right_eq : splitChild? row30328Orientation.signs box30328_17_gram306_run0 0 0 0 5 (195591629543831) true = box30328_17_gram306_right := by decide +kernel

private def box30328_17_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram306_left.bind (run row30328Orientation.signs 32 0x63b8a2b5b1a5867580733172b05287b0a1b0b2a071306520b31031726072b052b2a072a032707130a2b5a0b5b1a5b0a53172b052a1b0b2a072a03270a2b5a0b5b1a571a5b0a5b052a1b0b2a072a071303120a0b5b1a5a152b052b2a02150))).map Grid.toRows)
private def box30328_17_gram307_run0 : Option (Grid 12) := box30328_17_gram307_run0Rows.map Grid.ofRows
private theorem box30328_17_gram307_run0_eq : (box30328_17_gram306_left.bind (run row30328Orientation.signs 32 0x63b8a2b5b1a5867580733172b05287b0a1b0b2a071306520b31031726072b052b2a072a032707130a2b5a0b5b1a5b0a53172b052a1b0b2a072a03270a2b5a0b5b1a571a5b0a5b052a1b0b2a072a071303120a0b5b1a5a152b052b2a02150)) = box30328_17_gram307_run0 := by decide +kernel

private def box30328_17_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram307_run0.bind (run row30328Orientation.signs 15 0x63b8a2b5b1a5867580733172b05287b0a1b0b2a071306520b31031726072))).map Grid.toRows)
private def box30328_17_gram307_run32 : Option (Grid 12) := box30328_17_gram307_run32Rows.map Grid.ofRows
private theorem box30328_17_gram307_run32_eq : (box30328_17_gram307_run0.bind (run row30328Orientation.signs 15 0x63b8a2b5b1a5867580733172b05287b0a1b0b2a071306520b31031726072)) = box30328_17_gram307_run32 := by decide +kernel

private theorem box30328_17_gram307_run : box30328_17_gram306_left.bind (run row30328Orientation.signs 47 0x63b8a2b5b1a5867580733172b05287b0a1b0b2a071306520b31031726072b052b2a072a032707130a2b5a0b5b1a5b0a53172b052a1b0b2a072a03270a2b5a0b5b1a571a5b0a5b052a1b0b2a072a071303120a0b5b1a5a152b052b2a02150) = box30328_17_gram307_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x63b8a2b5b1a5867580733172b05287b0a1b0b2a071306520b31031726072b052b2a072a032707130a2b5a0b5b1a5b0a53172b052a1b0b2a072a03270a2b5a0b5b1a571a5b0a5b052a1b0b2a072a071303120a0b5b1a5a152b052b2a02150 box30328_17_gram307_run0_eq (box30328_17_gram307_run32_eq)

private def box30328_17_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram307_run32 0 0 0 7 (103422215487222) false).map Grid.toRows)
private def box30328_17_gram307_left : Option (Grid 12) := box30328_17_gram307_leftRows.map Grid.ofRows
private theorem box30328_17_gram307_left_eq : splitChild? row30328Orientation.signs box30328_17_gram307_run32 0 0 0 7 (103422215487222) false = box30328_17_gram307_left := by decide +kernel

private def box30328_17_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram307_run32 0 0 0 7 (103422215487222) true).map Grid.toRows)
private def box30328_17_gram307_right : Option (Grid 12) := box30328_17_gram307_rightRows.map Grid.ofRows
private theorem box30328_17_gram307_right_eq : splitChild? row30328Orientation.signs box30328_17_gram307_run32 0 0 0 7 (103422215487222) true = box30328_17_gram307_right := by decide +kernel

private def box30328_17_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram307_left.bind (run row30328Orientation.signs 32 0x207676857285867560738763726387326532873063b882b6b3a586738753a372805282a0b3105310321063b882b6a2b5b1a5a1758673a853b052b271637031707130b310531063b8b376b1a5a1723172607272a086706370327071307210))).map Grid.toRows)
private def box30328_17_gram308_run0 : Option (Grid 12) := box30328_17_gram308_run0Rows.map Grid.ofRows
private theorem box30328_17_gram308_run0_eq : (box30328_17_gram307_left.bind (run row30328Orientation.signs 32 0x207676857285867560738763726387326532873063b882b6b3a586738753a372805282a0b3105310321063b882b6a2b5b1a5a1758673a853b052b271637031707130b310531063b8b376b1a5a1723172607272a086706370327071307210)) = box30328_17_gram308_run0 := by decide +kernel

private def box30328_17_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram308_run0.bind (run row30328Orientation.signs 15 0x207676857285867560738763726387326532873063b882b6b3a586738753))).map Grid.toRows)
private def box30328_17_gram308_run32 : Option (Grid 12) := box30328_17_gram308_run32Rows.map Grid.ofRows
private theorem box30328_17_gram308_run32_eq : (box30328_17_gram308_run0.bind (run row30328Orientation.signs 15 0x207676857285867560738763726387326532873063b882b6b3a586738753)) = box30328_17_gram308_run32 := by decide +kernel

private theorem box30328_17_gram308_run : box30328_17_gram307_left.bind (run row30328Orientation.signs 47 0x207676857285867560738763726387326532873063b882b6b3a586738753a372805282a0b3105310321063b882b6a2b5b1a5a1758673a853b052b271637031707130b310531063b8b376b1a5a1723172607272a086706370327071307210) = box30328_17_gram308_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x207676857285867560738763726387326532873063b882b6b3a586738753a372805282a0b3105310321063b882b6a2b5b1a5a1758673a853b052b271637031707130b310531063b8b376b1a5a1723172607272a086706370327071307210 box30328_17_gram308_run0_eq (box30328_17_gram308_run32_eq)

def box30328_17_gram308 : Tree 12 := .close 47 0x207676857285867560738763726387326532873063b882b6b3a586738753a372805282a0b3105310321063b882b6a2b5b1a5a1758673a853b052b271637031707130b310531063b8b376b1a5a1723172607272a086706370327071307210
private theorem box30328_17_gram308_checked : box30328_17_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram307_left = true :=
  Tree.checkToFrom_close_eq box30328_17_gram308_run (by decide +kernel)

private def box30328_17_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram307_right.bind (run row30328Orientation.signs 32 0x63b8b387b386b37676856385867587658732653232a063708730531063b882b6a2b5a0b586736572a3726072b052805287b0b2a082a072a032a0a370637031707130b31063b882b6b376a0b5b0a58673a0738073a8533172607287b063705370327072507130))).map Grid.toRows)
private def box30328_17_gram309_run0 : Option (Grid 12) := box30328_17_gram309_run0Rows.map Grid.ofRows
private theorem box30328_17_gram309_run0_eq : (box30328_17_gram307_right.bind (run row30328Orientation.signs 32 0x63b8b387b386b37676856385867587658732653232a063708730531063b882b6a2b5a0b586736572a3726072b052805287b0b2a082a072a032a0a370637031707130b31063b882b6b376a0b5b0a58673a0738073a8533172607287b063705370327072507130)) = box30328_17_gram309_run0 := by decide +kernel

private def box30328_17_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram309_run0.bind (run row30328Orientation.signs 19 0x63b8b387b386b37676856385867587658732653232a063708730531063b882b6a2b5a0b58673))).map Grid.toRows)
private def box30328_17_gram309_run32 : Option (Grid 12) := box30328_17_gram309_run32Rows.map Grid.ofRows
private theorem box30328_17_gram309_run32_eq : (box30328_17_gram309_run0.bind (run row30328Orientation.signs 19 0x63b8b387b386b37676856385867587658732653232a063708730531063b882b6a2b5a0b58673)) = box30328_17_gram309_run32 := by decide +kernel

private theorem box30328_17_gram309_run : box30328_17_gram307_right.bind (run row30328Orientation.signs 51 0x63b8b387b386b37676856385867587658732653232a063708730531063b882b6a2b5a0b586736572a3726072b052805287b0b2a082a072a032a0a370637031707130b31063b882b6b376a0b5b0a58673a0738073a8533172607287b063705370327072507130) = box30328_17_gram309_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x63b8b387b386b37676856385867587658732653232a063708730531063b882b6a2b5a0b586736572a3726072b052805287b0b2a082a072a032a0a370637031707130b31063b882b6b376a0b5b0a58673a0738073a8533172607287b063705370327072507130 box30328_17_gram309_run0_eq (box30328_17_gram309_run32_eq)

def box30328_17_gram309 : Tree 12 := .close 51 0x63b8b387b386b37676856385867587658732653232a063708730531063b882b6a2b5a0b586736572a3726072b052805287b0b2a082a072a032a0a370637031707130b31063b882b6b376a0b5b0a58673a0738073a8533172607287b063705370327072507130
private theorem box30328_17_gram309_checked : box30328_17_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram307_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram309_run (by decide +kernel)

def box30328_17_gram307 : Tree 12 := .split 47 0x63b8a2b5b1a5867580733172b05287b0a1b0b2a071306520b31031726072b052b2a072a032707130a2b5a0b5b1a5b0a53172b052a1b0b2a072a03270a2b5a0b5b1a571a5b0a5b052a1b0b2a072a071303120a0b5b1a5a152b052b2a02150 0 7 (103422215487222) box30328_17_gram308 box30328_17_gram309
private theorem box30328_17_gram307_checked : box30328_17_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram306_left = true :=
  Tree.checkToFrom_split_eq box30328_17_gram307_run box30328_17_gram307_left_eq box30328_17_gram307_right_eq box30328_17_gram308_checked box30328_17_gram309_checked

private def box30328_17_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram306_right.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a586738073805287b082a063b882b6b376a2b5a0b5b0a58073a853b052805287b0b2a082a08670531063b8a8b782b6a2b5a0b5b0a5867380733172b05287b0b2a063707130312063b8b0a7b376a0b571a5b0a58675a853a3726072a15253703270725021506520))).map Grid.toRows)
private def box30328_17_gram310_run0 : Option (Grid 12) := box30328_17_gram310_run0Rows.map Grid.ofRows
private theorem box30328_17_gram310_run0_eq : (box30328_17_gram306_right.bind (run row30328Orientation.signs 32 0x52808250852082b68073805287b082a08670873082b6b0a586738073805287b082a063b882b6b376a2b5a0b5b0a58073a853b052805287b0b2a082a08670531063b8a8b782b6a2b5a0b5b0a5867380733172b05287b0b2a063707130312063b8b0a7b376a0b571a5b0a58675a853a3726072a15253703270725021506520)) = box30328_17_gram310_run0 := by decide +kernel

private def box30328_17_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram310_run0.bind (run row30328Orientation.signs 31 0x52808250852082b68073805287b082a08670873082b6b0a586738073805287b082a063b882b6b376a2b5a0b5b0a58073a853b052805287b0b2a082a08670))).map Grid.toRows)
private def box30328_17_gram310_run32 : Option (Grid 12) := box30328_17_gram310_run32Rows.map Grid.ofRows
private theorem box30328_17_gram310_run32_eq : (box30328_17_gram310_run0.bind (run row30328Orientation.signs 31 0x52808250852082b68073805287b082a08670873082b6b0a586738073805287b082a063b882b6b376a2b5a0b5b0a58073a853b052805287b0b2a082a08670)) = box30328_17_gram310_run32 := by decide +kernel

private theorem box30328_17_gram310_run : box30328_17_gram306_right.bind (run row30328Orientation.signs 63 0x52808250852082b68073805287b082a08670873082b6b0a586738073805287b082a063b882b6b376a2b5a0b5b0a58073a853b052805287b0b2a082a08670531063b8a8b782b6a2b5a0b5b0a5867380733172b05287b0b2a063707130312063b8b0a7b376a0b571a5b0a58675a853a3726072a15253703270725021506520) = box30328_17_gram310_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x52808250852082b68073805287b082a08670873082b6b0a586738073805287b082a063b882b6b376a2b5a0b5b0a58073a853b052805287b0b2a082a08670531063b8a8b782b6a2b5a0b5b0a5867380733172b05287b0b2a063707130312063b8b0a7b376a0b571a5b0a58675a853a3726072a15253703270725021506520 box30328_17_gram310_run0_eq (box30328_17_gram310_run32_eq)

def box30328_17_gram310 : Tree 12 := .close 63 0x52808250852082b68073805287b082a08670873082b6b0a586738073805287b082a063b882b6b376a2b5a0b5b0a58073a853b052805287b0b2a082a08670531063b8a8b782b6a2b5a0b5b0a5867380733172b05287b0b2a063707130312063b8b0a7b376a0b571a5b0a58675a853a3726072a15253703270725021506520
private theorem box30328_17_gram310_checked : box30328_17_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram306_right = true :=
  Tree.checkToFrom_close_eq box30328_17_gram310_run (by decide +kernel)

def box30328_17_gram306 : Tree 12 := .split 27 0x63b8b376a2b58670637080736072b3a772b56372b05287b0b2a072a03270a8b7a2b572b5a0b5b0a587b0b2a0b0a7a0b5b0a5ba75b075 0 5 (195591629543831) box30328_17_gram307 box30328_17_gram310
private theorem box30328_17_gram306_checked : box30328_17_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram304_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram306_run box30328_17_gram306_left_eq box30328_17_gram306_right_eq box30328_17_gram307_checked box30328_17_gram310_checked

def box30328_17_gram304 : Tree 12 := .split 3 0xa0b5b0a5a073 5 7 (-142641634079700) box30328_17_gram305 box30328_17_gram306
theorem box30328_17_gram304_checked : box30328_17_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_17_gram288_right = true :=
  Tree.checkToFrom_split_eq box30328_17_gram304_run box30328_17_gram304_left_eq box30328_17_gram304_right_eq box30328_17_gram305_checked box30328_17_gram306_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
