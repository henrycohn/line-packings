module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_16_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram280_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_16_gram294_run0 : Option (Grid 12) := box30328_16_gram294_run0Rows.map Grid.ofRows
private theorem box30328_16_gram294_run0_eq : (box30328_16_gram280_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_16_gram294_run0 := by decide +kernel

private theorem box30328_16_gram294_run : box30328_16_gram280_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_16_gram294_run0 :=
  box30328_16_gram294_run0_eq

private def box30328_16_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram294_run0 0 0 5 7 (-142113432226200) false).map Grid.toRows)
private def box30328_16_gram294_left : Option (Grid 12) := box30328_16_gram294_leftRows.map Grid.ofRows
private theorem box30328_16_gram294_left_eq : splitChild? row30328Orientation.signs box30328_16_gram294_run0 0 0 5 7 (-142113432226200) false = box30328_16_gram294_left := by decide +kernel

private def box30328_16_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram294_run0 0 0 5 7 (-142113432226200) true).map Grid.toRows)
private def box30328_16_gram294_right : Option (Grid 12) := box30328_16_gram294_rightRows.map Grid.ofRows
private theorem box30328_16_gram294_right_eq : splitChild? row30328Orientation.signs box30328_16_gram294_run0 0 0 5 7 (-142113432226200) true = box30328_16_gram294_right := by decide +kernel

private def box30328_16_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram294_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram295_run0 : Option (Grid 12) := box30328_16_gram295_run0Rows.map Grid.ofRows
private theorem box30328_16_gram295_run0_eq : (box30328_16_gram294_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram295_run0 := by decide +kernel

private theorem box30328_16_gram295_run : box30328_16_gram294_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram295_run0 :=
  box30328_16_gram295_run0_eq

def box30328_16_gram295 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram295_checked : box30328_16_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram294_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram295_run (by decide +kernel)

private def box30328_16_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram294_right.bind (run row30328Orientation.signs 32 0x63b8b3768675607272a06370652063b8b376a2b5a0b586756072b052b2a072a0637065206072b052a2b572b563a26372b2a072a03270a8b7a2b572b5a0b5b0a5b05287b0b2a065b7b3a7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_16_gram296_run0 : Option (Grid 12) := box30328_16_gram296_run0Rows.map Grid.ofRows
private theorem box30328_16_gram296_run0_eq : (box30328_16_gram294_right.bind (run row30328Orientation.signs 32 0x63b8b3768675607272a06370652063b8b376a2b5a0b586756072b052b2a072a0637065206072b052a2b572b563a26372b2a072a03270a8b7a2b572b5a0b5b0a5b05287b0b2a065b7b3a7b0a7a0b5b0a5ba75b075)) = box30328_16_gram296_run0 := by decide +kernel

private def box30328_16_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram296_run0.bind (run row30328Orientation.signs 10 0x63b8b3768675607272a06370652063b8b376a2b5))).map Grid.toRows)
private def box30328_16_gram296_run32 : Option (Grid 12) := box30328_16_gram296_run32Rows.map Grid.ofRows
private theorem box30328_16_gram296_run32_eq : (box30328_16_gram296_run0.bind (run row30328Orientation.signs 10 0x63b8b3768675607272a06370652063b8b376a2b5)) = box30328_16_gram296_run32 := by decide +kernel

private theorem box30328_16_gram296_run : box30328_16_gram294_right.bind (run row30328Orientation.signs 42 0x63b8b3768675607272a06370652063b8b376a2b5a0b586756072b052b2a072a0637065206072b052a2b572b563a26372b2a072a03270a8b7a2b572b5a0b5b0a5b05287b0b2a065b7b3a7b0a7a0b5b0a5ba75b075) = box30328_16_gram296_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x63b8b3768675607272a06370652063b8b376a2b5a0b586756072b052b2a072a0637065206072b052a2b572b563a26372b2a072a03270a8b7a2b572b5a0b5b0a5b05287b0b2a065b7b3a7b0a7a0b5b0a5ba75b075 box30328_16_gram296_run0_eq (box30328_16_gram296_run32_eq)

private def box30328_16_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram296_run32 0 0 0 5 (195384522475607) false).map Grid.toRows)
private def box30328_16_gram296_left : Option (Grid 12) := box30328_16_gram296_leftRows.map Grid.ofRows
private theorem box30328_16_gram296_left_eq : splitChild? row30328Orientation.signs box30328_16_gram296_run32 0 0 0 5 (195384522475607) false = box30328_16_gram296_left := by decide +kernel

private def box30328_16_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram296_run32 0 0 0 5 (195384522475607) true).map Grid.toRows)
private def box30328_16_gram296_right : Option (Grid 12) := box30328_16_gram296_rightRows.map Grid.ofRows
private theorem box30328_16_gram296_right_eq : splitChild? row30328Orientation.signs box30328_16_gram296_run32 0 0 0 5 (195384522475607) true = box30328_16_gram296_right := by decide +kernel

private def box30328_16_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram296_left.bind (run row30328Orientation.signs 32 0x63b8a2b5a0b586758073317271306520b31031726072b052b2a032707130b1a5b0a53172b052a1b0b2a072a07130a2b5a0b5b1a571a53172b052a1b0b2a0a0b5b1a571a5b0a5a152b05232702150))).map Grid.toRows)
private def box30328_16_gram297_run0 : Option (Grid 12) := box30328_16_gram297_run0Rows.map Grid.ofRows
private theorem box30328_16_gram297_run0_eq : (box30328_16_gram296_left.bind (run row30328Orientation.signs 32 0x63b8a2b5a0b586758073317271306520b31031726072b052b2a032707130b1a5b0a53172b052a1b0b2a072a07130a2b5a0b5b1a571a53172b052a1b0b2a0a0b5b1a571a5b0a5a152b05232702150)) = box30328_16_gram297_run0 := by decide +kernel

private def box30328_16_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram297_run0.bind (run row30328Orientation.signs 7 0x63b8a2b5a0b58675807331727130))).map Grid.toRows)
private def box30328_16_gram297_run32 : Option (Grid 12) := box30328_16_gram297_run32Rows.map Grid.ofRows
private theorem box30328_16_gram297_run32_eq : (box30328_16_gram297_run0.bind (run row30328Orientation.signs 7 0x63b8a2b5a0b58675807331727130)) = box30328_16_gram297_run32 := by decide +kernel

private theorem box30328_16_gram297_run : box30328_16_gram296_left.bind (run row30328Orientation.signs 39 0x63b8a2b5a0b586758073317271306520b31031726072b052b2a032707130b1a5b0a53172b052a1b0b2a072a07130a2b5a0b5b1a571a53172b052a1b0b2a0a0b5b1a571a5b0a5a152b05232702150) = box30328_16_gram297_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x63b8a2b5a0b586758073317271306520b31031726072b052b2a032707130b1a5b0a53172b052a1b0b2a072a07130a2b5a0b5b1a571a53172b052a1b0b2a0a0b5b1a571a5b0a5a152b05232702150 box30328_16_gram297_run0_eq (box30328_16_gram297_run32_eq)

private def box30328_16_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram297_run32 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram297_left : Option (Grid 12) := box30328_16_gram297_leftRows.map Grid.ofRows
private theorem box30328_16_gram297_left_eq : splitChild? row30328Orientation.signs box30328_16_gram297_run32 0 0 0 7 (103035995500932) false = box30328_16_gram297_left := by decide +kernel

private def box30328_16_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram297_run32 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram297_right : Option (Grid 12) := box30328_16_gram297_rightRows.map Grid.ofRows
private theorem box30328_16_gram297_right_eq : splitChild? row30328Orientation.signs box30328_16_gram297_run32 0 0 0 7 (103035995500932) true = box30328_16_gram297_right := by decide +kernel

private def box30328_16_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram297_left.bind (run row30328Orientation.signs 32 0x856353828532653263b882b686538253653282a065205310321063b882b6a2b58673a8536072b27187b072a0637031707130b310531063b8b376a2b5b1a5b27586738073a1723172607287b072a06370327071307210))).map Grid.toRows)
private def box30328_16_gram298_run0 : Option (Grid 12) := box30328_16_gram298_run0Rows.map Grid.ofRows
private theorem box30328_16_gram298_run0_eq : (box30328_16_gram297_left.bind (run row30328Orientation.signs 32 0x856353828532653263b882b686538253653282a065205310321063b882b6a2b58673a8536072b27187b072a0637031707130b310531063b8b376a2b5b1a5b27586738073a1723172607287b072a06370327071307210)) = box30328_16_gram298_run0 := by decide +kernel

private def box30328_16_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram298_run0.bind (run row30328Orientation.signs 11 0x856353828532653263b882b686538253653282a06520))).map Grid.toRows)
private def box30328_16_gram298_run32 : Option (Grid 12) := box30328_16_gram298_run32Rows.map Grid.ofRows
private theorem box30328_16_gram298_run32_eq : (box30328_16_gram298_run0.bind (run row30328Orientation.signs 11 0x856353828532653263b882b686538253653282a06520)) = box30328_16_gram298_run32 := by decide +kernel

private theorem box30328_16_gram298_run : box30328_16_gram297_left.bind (run row30328Orientation.signs 43 0x856353828532653263b882b686538253653282a065205310321063b882b6a2b58673a8536072b27187b072a0637031707130b310531063b8b376a2b5b1a5b27586738073a1723172607287b072a06370327071307210) = box30328_16_gram298_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x856353828532653263b882b686538253653282a065205310321063b882b6a2b58673a8536072b27187b072a0637031707130b310531063b8b376a2b5b1a5b27586738073a1723172607287b072a06370327071307210 box30328_16_gram298_run0_eq (box30328_16_gram298_run32_eq)

def box30328_16_gram298 : Tree 12 := .close 43 0x856353828532653263b882b686538253653282a065205310321063b882b6a2b58673a8536072b27187b072a0637031707130b310531063b8b376a2b5b1a5b27586738073a1723172607287b072a06370327071307210
private theorem box30328_16_gram298_checked : box30328_16_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram297_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram298_run (by decide +kernel)

private def box30328_16_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram297_right.bind (run row30328Orientation.signs 32 0x7086807676858675876580738732653287b032a08730531063b882b6a2b5a0b5b0a58673a3726072b052805287b0b2a082a072a032a0a37063703170b31063b882b6b376a0b5b0a58673a0738073a853a3723172607287b063705370327072507130))).map Grid.toRows)
private def box30328_16_gram299_run0 : Option (Grid 12) := box30328_16_gram299_run0Rows.map Grid.ofRows
private theorem box30328_16_gram299_run0_eq : (box30328_16_gram297_right.bind (run row30328Orientation.signs 32 0x7086807676858675876580738732653287b032a08730531063b882b6a2b5a0b5b0a58673a3726072b052805287b0b2a082a072a032a0a37063703170b31063b882b6b376a0b5b0a58673a0738073a853a3723172607287b063705370327072507130)) = box30328_16_gram299_run0 := by decide +kernel

private def box30328_16_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram299_run0.bind (run row30328Orientation.signs 17 0x7086807676858675876580738732653287b032a08730531063b882b6a2b5a0b5b0a5))).map Grid.toRows)
private def box30328_16_gram299_run32 : Option (Grid 12) := box30328_16_gram299_run32Rows.map Grid.ofRows
private theorem box30328_16_gram299_run32_eq : (box30328_16_gram299_run0.bind (run row30328Orientation.signs 17 0x7086807676858675876580738732653287b032a08730531063b882b6a2b5a0b5b0a5)) = box30328_16_gram299_run32 := by decide +kernel

private theorem box30328_16_gram299_run : box30328_16_gram297_right.bind (run row30328Orientation.signs 49 0x7086807676858675876580738732653287b032a08730531063b882b6a2b5a0b5b0a58673a3726072b052805287b0b2a082a072a032a0a37063703170b31063b882b6b376a0b5b0a58673a0738073a853a3723172607287b063705370327072507130) = box30328_16_gram299_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x7086807676858675876580738732653287b032a08730531063b882b6a2b5a0b5b0a58673a3726072b052805287b0b2a082a072a032a0a37063703170b31063b882b6b376a0b5b0a58673a0738073a853a3723172607287b063705370327072507130 box30328_16_gram299_run0_eq (box30328_16_gram299_run32_eq)

def box30328_16_gram299 : Tree 12 := .close 49 0x7086807676858675876580738732653287b032a08730531063b882b6a2b5a0b5b0a58673a3726072b052805287b0b2a082a072a032a0a37063703170b31063b882b6b376a0b5b0a58673a0738073a853a3723172607287b063705370327072507130
private theorem box30328_16_gram299_checked : box30328_16_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram297_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram299_run (by decide +kernel)

def box30328_16_gram297 : Tree 12 := .split 39 0x63b8a2b5a0b586758073317271306520b31031726072b052b2a032707130b1a5b0a53172b052a1b0b2a072a07130a2b5a0b5b1a571a53172b052a1b0b2a0a0b5b1a571a5b0a5a152b05232702150 0 7 (103035995500932) box30328_16_gram298 box30328_16_gram299
private theorem box30328_16_gram297_checked : box30328_16_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram296_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram297_run box30328_16_gram297_left_eq box30328_16_gram297_right_eq box30328_16_gram298_checked box30328_16_gram299_checked

private def box30328_16_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram296_right.bind (run row30328Orientation.signs 32 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a08730531063b882b6b376a2b5a0b5b0a586738073a853a3723172b052805287b0b2a082a07130531063b8a8b782b6b376a2b5a0b5b0a586738073a8533172b05287b0b2a0a37063707130312063b8b376a0b571a5b0a586756072a152637053703270725021506520))).map Grid.toRows)
private def box30328_16_gram300_run0 : Option (Grid 12) := box30328_16_gram300_run0Rows.map Grid.ofRows
private theorem box30328_16_gram300_run0_eq : (box30328_16_gram296_right.bind (run row30328Orientation.signs 32 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a08730531063b882b6b376a2b5a0b5b0a586738073a853a3723172b052805287b0b2a082a07130531063b8a8b782b6b376a2b5a0b5b0a586738073a8533172b05287b0b2a0a37063707130312063b8b376a0b571a5b0a586756072a152637053703270725021506520)) = box30328_16_gram300_run0 := by decide +kernel

private def box30328_16_gram300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram300_run0.bind (run row30328Orientation.signs 32 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a08730531063b882b6b376a2b5a0b5b0a586738073a853a3723172b052805287b0b2a082a071305310))).map Grid.toRows)
private def box30328_16_gram300_run32 : Option (Grid 12) := box30328_16_gram300_run32Rows.map Grid.ofRows
private theorem box30328_16_gram300_run32_eq : (box30328_16_gram300_run0.bind (run row30328Orientation.signs 32 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a08730531063b882b6b376a2b5a0b5b0a586738073a853a3723172b052805287b0b2a082a071305310)) = box30328_16_gram300_run32 := by decide +kernel

private def box30328_16_gram300_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram300_run32.bind (run row30328Orientation.signs 12 0x875282a072808730852082b68073805287b082a086708730))).map Grid.toRows)
private def box30328_16_gram300_run64 : Option (Grid 12) := box30328_16_gram300_run64Rows.map Grid.ofRows
private theorem box30328_16_gram300_run64_eq : (box30328_16_gram300_run32.bind (run row30328Orientation.signs 12 0x875282a072808730852082b68073805287b082a086708730)) = box30328_16_gram300_run64 := by decide +kernel

private theorem box30328_16_gram300_run : box30328_16_gram296_right.bind (run row30328Orientation.signs 76 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a08730531063b882b6b376a2b5a0b5b0a586738073a853a3723172b052805287b0b2a082a07130531063b8a8b782b6b376a2b5a0b5b0a586738073a8533172b05287b0b2a0a37063707130312063b8b376a0b571a5b0a586756072a152637053703270725021506520) = box30328_16_gram300_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a08730531063b882b6b376a2b5a0b5b0a586738073a853a3723172b052805287b0b2a082a07130531063b8a8b782b6b376a2b5a0b5b0a586738073a8533172b05287b0b2a0a37063707130312063b8b376a0b571a5b0a586756072a152637053703270725021506520 box30328_16_gram300_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a08730531063b882b6b376a2b5a0b5b0a586738073a853a3723172b052805287b0b2a082a071305310 box30328_16_gram300_run32_eq (box30328_16_gram300_run64_eq))

def box30328_16_gram300 : Tree 12 := .close 76 0x875282a072808730852082b68073805287b082a08670873082b6a2b5a0b5b0a586738073a853b052805287b0b2a082a08730531063b882b6b376a2b5a0b5b0a586738073a853a3723172b052805287b0b2a082a07130531063b8a8b782b6b376a2b5a0b5b0a586738073a8533172b05287b0b2a0a37063707130312063b8b376a0b571a5b0a586756072a152637053703270725021506520
private theorem box30328_16_gram300_checked : box30328_16_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram296_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram300_run (by decide +kernel)

def box30328_16_gram296 : Tree 12 := .split 42 0x63b8b3768675607272a06370652063b8b376a2b5a0b586756072b052b2a072a0637065206072b052a2b572b563a26372b2a072a03270a8b7a2b572b5a0b5b0a5b05287b0b2a065b7b3a7b0a7a0b5b0a5ba75b075 0 5 (195384522475607) box30328_16_gram297 box30328_16_gram300
private theorem box30328_16_gram296_checked : box30328_16_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram294_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram296_run box30328_16_gram296_left_eq box30328_16_gram296_right_eq box30328_16_gram297_checked box30328_16_gram300_checked

def box30328_16_gram294 : Tree 12 := .split 1 0xa073 5 7 (-142113432226200) box30328_16_gram295 box30328_16_gram296
theorem box30328_16_gram294_checked : box30328_16_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram280_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram294_run box30328_16_gram294_left_eq box30328_16_gram294_right_eq box30328_16_gram295_checked box30328_16_gram296_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
