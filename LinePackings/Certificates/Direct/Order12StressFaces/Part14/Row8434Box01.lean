module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8434_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box8434_1_start : Option (Grid 12) := box8434_1_startRows.map Grid.ofRows
private theorem box8434_1_start_eq : (some (angleStart row8434Pattern row8434Cuts (204157319045446, 204526754952379))) = box8434_1_start := by decide +kernel

private def box8434_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_start.bind (run row8434Orientation.signs 17 0x61202130321075b954b976a864a887a6ba9598748374817480747143403121303210))).map Grid.toRows)
private def box8434_1_gram0_run0 : Option (Grid 12) := box8434_1_gram0_run0Rows.map Grid.ofRows
private theorem box8434_1_gram0_run0_eq : (box8434_1_start.bind (run row8434Orientation.signs 17 0x61202130321075b954b976a864a887a6ba9598748374817480747143403121303210)) = box8434_1_gram0_run0 := by decide +kernel

private theorem box8434_1_gram0_run : box8434_1_start.bind (run row8434Orientation.signs 17 0x61202130321075b954b976a864a887a6ba9598748374817480747143403121303210) = box8434_1_gram0_run0 :=
  box8434_1_gram0_run0_eq

private def box8434_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram0_run0 0 0 1 8 (122744511321100) false).map Grid.toRows)
private def box8434_1_gram0_left : Option (Grid 12) := box8434_1_gram0_leftRows.map Grid.ofRows
private theorem box8434_1_gram0_left_eq : splitChild? row8434Orientation.signs box8434_1_gram0_run0 0 0 1 8 (122744511321100) false = box8434_1_gram0_left := by decide +kernel

private def box8434_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram0_run0 0 0 1 8 (122744511321100) true).map Grid.toRows)
private def box8434_1_gram0_right : Option (Grid 12) := box8434_1_gram0_rightRows.map Grid.ofRows
private theorem box8434_1_gram0_right_eq : splitChild? row8434Orientation.signs box8434_1_gram0_run0 0 0 1 8 (122744511321100) true = box8434_1_gram0_right := by decide +kernel

private def box8434_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184))).map Grid.toRows)
private def box8434_1_gram1_run0 : Option (Grid 12) := box8434_1_gram1_run0Rows.map Grid.ofRows
private theorem box8434_1_gram1_run0_eq : (box8434_1_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184)) = box8434_1_gram1_run0 := by decide +kernel

private theorem box8434_1_gram1_run : box8434_1_gram0_left.bind (run row8434Orientation.signs 2 0xa1846184) = box8434_1_gram1_run0 :=
  box8434_1_gram1_run0_eq

private def box8434_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram1_run0 0 0 1 7 (66364392444008) false).map Grid.toRows)
private def box8434_1_gram1_left : Option (Grid 12) := box8434_1_gram1_leftRows.map Grid.ofRows
private theorem box8434_1_gram1_left_eq : splitChild? row8434Orientation.signs box8434_1_gram1_run0 0 0 1 7 (66364392444008) false = box8434_1_gram1_left := by decide +kernel

private def box8434_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram1_run0 0 0 1 7 (66364392444008) true).map Grid.toRows)
private def box8434_1_gram1_right : Option (Grid 12) := box8434_1_gram1_rightRows.map Grid.ofRows
private theorem box8434_1_gram1_right_eq : splitChild? row8434Orientation.signs box8434_1_gram1_run0 0 0 1 7 (66364392444008) true = box8434_1_gram1_right := by decide +kernel

private def box8434_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram1_left.bind (run row8434Orientation.signs 14 0x80419074407190a4a07470434071a04191a4a1747043437140717031))).map Grid.toRows)
private def box8434_1_gram2_run0 : Option (Grid 12) := box8434_1_gram2_run0Rows.map Grid.ofRows
private theorem box8434_1_gram2_run0_eq : (box8434_1_gram1_left.bind (run row8434Orientation.signs 14 0x80419074407190a4a07470434071a04191a4a1747043437140717031)) = box8434_1_gram2_run0 := by decide +kernel

private theorem box8434_1_gram2_run : box8434_1_gram1_left.bind (run row8434Orientation.signs 14 0x80419074407190a4a07470434071a04191a4a1747043437140717031) = box8434_1_gram2_run0 :=
  box8434_1_gram2_run0_eq

private def box8434_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram2_run0 0 0 1 8 (81853389505460) false).map Grid.toRows)
private def box8434_1_gram2_left : Option (Grid 12) := box8434_1_gram2_leftRows.map Grid.ofRows
private theorem box8434_1_gram2_left_eq : splitChild? row8434Orientation.signs box8434_1_gram2_run0 0 0 1 8 (81853389505460) false = box8434_1_gram2_left := by decide +kernel

private def box8434_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram2_run0 0 0 1 8 (81853389505460) true).map Grid.toRows)
private def box8434_1_gram2_right : Option (Grid 12) := box8434_1_gram2_rightRows.map Grid.ofRows
private theorem box8434_1_gram2_right_eq : splitChild? row8434Orientation.signs box8434_1_gram2_run0 0 0 1 8 (81853389505460) true = box8434_1_gram2_right := by decide +kernel

private def box8434_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram2_left.bind (run row8434Orientation.signs 32 0xa8108096a08690a4a08140718031831060a88096a086a0749074708180966071803160a883a6607463a876946491639176a864a861a8a8948071984187418341))).map Grid.toRows)
private def box8434_1_gram3_run0 : Option (Grid 12) := box8434_1_gram3_run0Rows.map Grid.ofRows
private theorem box8434_1_gram3_run0_eq : (box8434_1_gram2_left.bind (run row8434Orientation.signs 32 0xa8108096a08690a4a08140718031831060a88096a086a0749074708180966071803160a883a6607463a876946491639176a864a861a8a8948071984187418341)) = box8434_1_gram3_run0 := by decide +kernel

private theorem box8434_1_gram3_run : box8434_1_gram2_left.bind (run row8434Orientation.signs 32 0xa8108096a08690a4a08140718031831060a88096a086a0749074708180966071803160a883a6607463a876946491639176a864a861a8a8948071984187418341) = box8434_1_gram3_run0 :=
  box8434_1_gram3_run0_eq

def box8434_1_gram3 : Tree 12 := .close 32 0xa8108096a08690a4a08140718031831060a88096a086a0749074708180966071803160a883a6607463a876946491639176a864a861a8a8948071984187418341
private theorem box8434_1_gram3_checked : box8434_1_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box8434_1_gram3_run (by decide +kernel)

private def box8434_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram2_right.bind (run row8434Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box8434_1_gram4_run0 : Option (Grid 12) := box8434_1_gram4_run0Rows.map Grid.ofRows
private theorem box8434_1_gram4_run0_eq : (box8434_1_gram2_right.bind (run row8434Orientation.signs 1 0x61a8)) = box8434_1_gram4_run0 := by decide +kernel

private theorem box8434_1_gram4_run : box8434_1_gram2_right.bind (run row8434Orientation.signs 1 0x61a8) = box8434_1_gram4_run0 :=
  box8434_1_gram4_run0_eq

private def box8434_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram4_run0 0 0 1 7 (40522563336824) false).map Grid.toRows)
private def box8434_1_gram4_left : Option (Grid 12) := box8434_1_gram4_leftRows.map Grid.ofRows
private theorem box8434_1_gram4_left_eq : splitChild? row8434Orientation.signs box8434_1_gram4_run0 0 0 1 7 (40522563336824) false = box8434_1_gram4_left := by decide +kernel

private def box8434_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram4_run0 0 0 1 7 (40522563336824) true).map Grid.toRows)
private def box8434_1_gram4_right : Option (Grid 12) := box8434_1_gram4_rightRows.map Grid.ofRows
private theorem box8434_1_gram4_right_eq : splitChild? row8434Orientation.signs box8434_1_gram4_run0 0 0 1 7 (40522563336824) true = box8434_1_gram4_right := by decide +kernel

private def box8434_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram4_left.bind (run row8434Orientation.signs 29 0x7054506260526591607154a051a06170a074507470545062769165916071617054a754a1769175916071407161a851a4a1746074704376914371))).map Grid.toRows)
private def box8434_1_gram5_run0 : Option (Grid 12) := box8434_1_gram5_run0Rows.map Grid.ofRows
private theorem box8434_1_gram5_run0_eq : (box8434_1_gram4_left.bind (run row8434Orientation.signs 29 0x7054506260526591607154a051a06170a074507470545062769165916071617054a754a1769175916071407161a851a4a1746074704376914371)) = box8434_1_gram5_run0 := by decide +kernel

private theorem box8434_1_gram5_run : box8434_1_gram4_left.bind (run row8434Orientation.signs 29 0x7054506260526591607154a051a06170a074507470545062769165916071617054a754a1769175916071407161a851a4a1746074704376914371) = box8434_1_gram5_run0 :=
  box8434_1_gram5_run0_eq

def box8434_1_gram5 : Tree 12 := .close 29 0x7054506260526591607154a051a06170a074507470545062769165916071617054a754a1769175916071407161a851a4a1746074704376914371
private theorem box8434_1_gram5_checked : box8434_1_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box8434_1_gram5_run (by decide +kernel)

private def box8434_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram4_right.bind (run row8434Orientation.signs 18 0x90869074605250a165919841617060a891a451a4a174a074769180716071407187417031))).map Grid.toRows)
private def box8434_1_gram6_run0 : Option (Grid 12) := box8434_1_gram6_run0Rows.map Grid.ofRows
private theorem box8434_1_gram6_run0_eq : (box8434_1_gram4_right.bind (run row8434Orientation.signs 18 0x90869074605250a165919841617060a891a451a4a174a074769180716071407187417031)) = box8434_1_gram6_run0 := by decide +kernel

private theorem box8434_1_gram6_run : box8434_1_gram4_right.bind (run row8434Orientation.signs 18 0x90869074605250a165919841617060a891a451a4a174a074769180716071407187417031) = box8434_1_gram6_run0 :=
  box8434_1_gram6_run0_eq

def box8434_1_gram6 : Tree 12 := .close 18 0x90869074605250a165919841617060a891a451a4a174a074769180716071407187417031
private theorem box8434_1_gram6_checked : box8434_1_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box8434_1_gram6_run (by decide +kernel)

def box8434_1_gram4 : Tree 12 := .split 1 0x61a8 1 7 (40522563336824) box8434_1_gram5 box8434_1_gram6
private theorem box8434_1_gram4_checked : box8434_1_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_1_gram4_run box8434_1_gram4_left_eq box8434_1_gram4_right_eq box8434_1_gram5_checked box8434_1_gram6_checked

def box8434_1_gram2 : Tree 12 := .split 14 0x80419074407190a4a07470434071a04191a4a1747043437140717031 1 8 (81853389505460) box8434_1_gram3 box8434_1_gram4
private theorem box8434_1_gram2_checked : box8434_1_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_1_gram2_run box8434_1_gram2_left_eq box8434_1_gram2_right_eq box8434_1_gram3_checked box8434_1_gram4_checked

private def box8434_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram1_right.bind (run row8434Orientation.signs 32 0x64a8a397a09783a6829691a451a4a8949874b3749374a174907471434371607140718741703163a8b073714343716097b48783749074714398a1769143719071874190417031403161a8639793a491a4a174817471434371))).map Grid.toRows)
private def box8434_1_gram7_run0 : Option (Grid 12) := box8434_1_gram7_run0Rows.map Grid.ofRows
private theorem box8434_1_gram7_run0_eq : (box8434_1_gram1_right.bind (run row8434Orientation.signs 32 0x64a8a397a09783a6829691a451a4a8949874b3749374a174907471434371607140718741703163a8b073714343716097b48783749074714398a1769143719071874190417031403161a8639793a491a4a174817471434371)) = box8434_1_gram7_run0 := by decide +kernel

private def box8434_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram7_run0.bind (run row8434Orientation.signs 12 0x64a8a397a09783a6829691a451a4a8949874b3749374a174))).map Grid.toRows)
private def box8434_1_gram7_run32 : Option (Grid 12) := box8434_1_gram7_run32Rows.map Grid.ofRows
private theorem box8434_1_gram7_run32_eq : (box8434_1_gram7_run0.bind (run row8434Orientation.signs 12 0x64a8a397a09783a6829691a451a4a8949874b3749374a174)) = box8434_1_gram7_run32 := by decide +kernel

private theorem box8434_1_gram7_run : box8434_1_gram1_right.bind (run row8434Orientation.signs 44 0x64a8a397a09783a6829691a451a4a8949874b3749374a174907471434371607140718741703163a8b073714343716097b48783749074714398a1769143719071874190417031403161a8639793a491a4a174817471434371) = box8434_1_gram7_run32 :=
  run_from_eq row8434Orientation.signs 32 12 0x64a8a397a09783a6829691a451a4a8949874b3749374a174907471434371607140718741703163a8b073714343716097b48783749074714398a1769143719071874190417031403161a8639793a491a4a174817471434371 box8434_1_gram7_run0_eq (box8434_1_gram7_run32_eq)

private def box8434_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram7_run32 0 0 1 8 (96512694099227) false).map Grid.toRows)
private def box8434_1_gram7_left : Option (Grid 12) := box8434_1_gram7_leftRows.map Grid.ofRows
private theorem box8434_1_gram7_left_eq : splitChild? row8434Orientation.signs box8434_1_gram7_run32 0 0 1 8 (96512694099227) false = box8434_1_gram7_left := by decide +kernel

private def box8434_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram7_run32 0 0 1 8 (96512694099227) true).map Grid.toRows)
private def box8434_1_gram7_right : Option (Grid 12) := box8434_1_gram7_rightRows.map Grid.ofRows
private theorem box8434_1_gram7_right_eq : splitChild? row8434Orientation.signs box8434_1_gram7_run32 0 0 1 8 (96512694099227) true = box8434_1_gram7_right := by decide +kernel

private def box8434_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram7_left.bind (run row8434Orientation.signs 19 0x806282919261613063a861a860a883a682968096928691a4a8949874a1838371807187418031))).map Grid.toRows)
private def box8434_1_gram8_run0 : Option (Grid 12) := box8434_1_gram8_run0Rows.map Grid.ofRows
private theorem box8434_1_gram8_run0_eq : (box8434_1_gram7_left.bind (run row8434Orientation.signs 19 0x806282919261613063a861a860a883a682968096928691a4a8949874a1838371807187418031)) = box8434_1_gram8_run0 := by decide +kernel

private theorem box8434_1_gram8_run : box8434_1_gram7_left.bind (run row8434Orientation.signs 19 0x806282919261613063a861a860a883a682968096928691a4a8949874a1838371807187418031) = box8434_1_gram8_run0 :=
  box8434_1_gram8_run0_eq

def box8434_1_gram8 : Tree 12 := .close 19 0x806282919261613063a861a860a883a682968096928691a4a8949874a1838371807187418031
private theorem box8434_1_gram8_checked : box8434_1_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box8434_1_gram8_run (by decide +kernel)

private def box8434_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram7_right.bind (run row8434Orientation.signs 5 0x607176947691649161a8))).map Grid.toRows)
private def box8434_1_gram9_run0 : Option (Grid 12) := box8434_1_gram9_run0Rows.map Grid.ofRows
private theorem box8434_1_gram9_run0_eq : (box8434_1_gram7_right.bind (run row8434Orientation.signs 5 0x607176947691649161a8)) = box8434_1_gram9_run0 := by decide +kernel

private theorem box8434_1_gram9_run : box8434_1_gram7_right.bind (run row8434Orientation.signs 5 0x607176947691649161a8) = box8434_1_gram9_run0 :=
  box8434_1_gram9_run0_eq

private def box8434_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram9_run0 0 0 1 7 (86802352163773) false).map Grid.toRows)
private def box8434_1_gram9_left : Option (Grid 12) := box8434_1_gram9_leftRows.map Grid.ofRows
private theorem box8434_1_gram9_left_eq : splitChild? row8434Orientation.signs box8434_1_gram9_run0 0 0 1 7 (86802352163773) false = box8434_1_gram9_left := by decide +kernel

private def box8434_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram9_run0 0 0 1 7 (86802352163773) true).map Grid.toRows)
private def box8434_1_gram9_right : Option (Grid 12) := box8434_1_gram9_rightRows.map Grid.ofRows
private theorem box8434_1_gram9_right_eq : splitChild? row8434Orientation.signs box8434_1_gram9_run0 0 0 1 7 (86802352163773) true = box8434_1_gram9_right := by decide +kernel

private def box8434_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram9_left.bind (run row8434Orientation.signs 28 0x952151a021909260925050b960a8a09780969086b0a591a451a4a8949874a174a07490745074b04350626591807160714071874170316170))).map Grid.toRows)
private def box8434_1_gram10_run0 : Option (Grid 12) := box8434_1_gram10_run0Rows.map Grid.ofRows
private theorem box8434_1_gram10_run0_eq : (box8434_1_gram9_left.bind (run row8434Orientation.signs 28 0x952151a021909260925050b960a8a09780969086b0a591a451a4a8949874a174a07490745074b04350626591807160714071874170316170)) = box8434_1_gram10_run0 := by decide +kernel

private theorem box8434_1_gram10_run : box8434_1_gram9_left.bind (run row8434Orientation.signs 28 0x952151a021909260925050b960a8a09780969086b0a591a451a4a8949874a174a07490745074b04350626591807160714071874170316170) = box8434_1_gram10_run0 :=
  box8434_1_gram10_run0_eq

def box8434_1_gram10 : Tree 12 := .close 28 0x952151a021909260925050b960a8a09780969086b0a591a451a4a8949874a174a07490745074b04350626591807160714071874170316170
private theorem box8434_1_gram10_checked : box8434_1_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box8434_1_gram10_run (by decide +kernel)

private def box8434_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram9_right.bind (run row8434Orientation.signs 29 0x9261925151a02190613063a861a860a8a09780969286908691a451a4a8949874a174907480745074714350628371437180716071407187417031))).map Grid.toRows)
private def box8434_1_gram11_run0 : Option (Grid 12) := box8434_1_gram11_run0Rows.map Grid.ofRows
private theorem box8434_1_gram11_run0_eq : (box8434_1_gram9_right.bind (run row8434Orientation.signs 29 0x9261925151a02190613063a861a860a8a09780969286908691a451a4a8949874a174907480745074714350628371437180716071407187417031)) = box8434_1_gram11_run0 := by decide +kernel

private theorem box8434_1_gram11_run : box8434_1_gram9_right.bind (run row8434Orientation.signs 29 0x9261925151a02190613063a861a860a8a09780969286908691a451a4a8949874a174907480745074714350628371437180716071407187417031) = box8434_1_gram11_run0 :=
  box8434_1_gram11_run0_eq

def box8434_1_gram11 : Tree 12 := .close 29 0x9261925151a02190613063a861a860a8a09780969286908691a451a4a8949874a174907480745074714350628371437180716071407187417031
private theorem box8434_1_gram11_checked : box8434_1_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box8434_1_gram11_run (by decide +kernel)

def box8434_1_gram9 : Tree 12 := .split 5 0x607176947691649161a8 1 7 (86802352163773) box8434_1_gram10 box8434_1_gram11
private theorem box8434_1_gram9_checked : box8434_1_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box8434_1_gram9_run box8434_1_gram9_left_eq box8434_1_gram9_right_eq box8434_1_gram10_checked box8434_1_gram11_checked

def box8434_1_gram7 : Tree 12 := .split 44 0x64a8a397a09783a6829691a451a4a8949874b3749374a174907471434371607140718741703163a8b073714343716097b48783749074714398a1769143719071874190417031403161a8639793a491a4a174817471434371 1 8 (96512694099227) box8434_1_gram8 box8434_1_gram9
private theorem box8434_1_gram7_checked : box8434_1_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_1_gram7_run box8434_1_gram7_left_eq box8434_1_gram7_right_eq box8434_1_gram8_checked box8434_1_gram9_checked

def box8434_1_gram1 : Tree 12 := .split 2 0xa1846184 1 7 (66364392444008) box8434_1_gram2 box8434_1_gram7
private theorem box8434_1_gram1_checked : box8434_1_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_1_gram1_run box8434_1_gram1_left_eq box8434_1_gram1_right_eq box8434_1_gram2_checked box8434_1_gram7_checked

private def box8434_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram0_right.bind (run row8434Orientation.signs 1 0xb184))).map Grid.toRows)
private def box8434_1_gram12_run0 : Option (Grid 12) := box8434_1_gram12_run0Rows.map Grid.ofRows
private theorem box8434_1_gram12_run0_eq : (box8434_1_gram0_right.bind (run row8434Orientation.signs 1 0xb184)) = box8434_1_gram12_run0 := by decide +kernel

private theorem box8434_1_gram12_run : box8434_1_gram0_right.bind (run row8434Orientation.signs 1 0xb184) = box8434_1_gram12_run0 :=
  box8434_1_gram12_run0_eq

private def box8434_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram12_run0 0 0 1 7 (66364392444008) false).map Grid.toRows)
private def box8434_1_gram12_left : Option (Grid 12) := box8434_1_gram12_leftRows.map Grid.ofRows
private theorem box8434_1_gram12_left_eq : splitChild? row8434Orientation.signs box8434_1_gram12_run0 0 0 1 7 (66364392444008) false = box8434_1_gram12_left := by decide +kernel

private def box8434_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram12_run0 0 0 1 7 (66364392444008) true).map Grid.toRows)
private def box8434_1_gram12_right : Option (Grid 12) := box8434_1_gram12_rightRows.map Grid.ofRows
private theorem box8434_1_gram12_right_eq : splitChild? row8434Orientation.signs box8434_1_gram12_run0 0 0 1 7 (66364392444008) true = box8434_1_gram12_right := by decide +kernel

private def box8434_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram12_left.bind (run row8434Orientation.signs 6 0xa04161a991a451a4a174a197))).map Grid.toRows)
private def box8434_1_gram13_run0 : Option (Grid 12) := box8434_1_gram13_run0Rows.map Grid.ofRows
private theorem box8434_1_gram13_run0_eq : (box8434_1_gram12_left.bind (run row8434Orientation.signs 6 0xa04161a991a451a4a174a197)) = box8434_1_gram13_run0 := by decide +kernel

private theorem box8434_1_gram13_run : box8434_1_gram12_left.bind (run row8434Orientation.signs 6 0xa04161a991a451a4a174a197) = box8434_1_gram13_run0 :=
  box8434_1_gram13_run0_eq

private def box8434_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram13_run0 0 0 1 8 (163635633136739) false).map Grid.toRows)
private def box8434_1_gram13_left : Option (Grid 12) := box8434_1_gram13_leftRows.map Grid.ofRows
private theorem box8434_1_gram13_left_eq : splitChild? row8434Orientation.signs box8434_1_gram13_run0 0 0 1 8 (163635633136739) false = box8434_1_gram13_left := by decide +kernel

private def box8434_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram13_run0 0 0 1 8 (163635633136739) true).map Grid.toRows)
private def box8434_1_gram13_right : Option (Grid 12) := box8434_1_gram13_rightRows.map Grid.ofRows
private theorem box8434_1_gram13_right_eq : splitChild? row8434Orientation.signs box8434_1_gram13_run0 0 0 1 8 (163635633136739) true = box8434_1_gram13_right := by decide +kernel

private def box8434_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram13_left.bind (run row8434Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box8434_1_gram14_run0 : Option (Grid 12) := box8434_1_gram14_run0Rows.map Grid.ofRows
private theorem box8434_1_gram14_run0_eq : (box8434_1_gram13_left.bind (run row8434Orientation.signs 1 0x61a8)) = box8434_1_gram14_run0 := by decide +kernel

private theorem box8434_1_gram14_run : box8434_1_gram13_left.bind (run row8434Orientation.signs 1 0x61a8) = box8434_1_gram14_run0 :=
  box8434_1_gram14_run0_eq

private def box8434_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram14_run0 0 0 1 7 (40522563336824) false).map Grid.toRows)
private def box8434_1_gram14_left : Option (Grid 12) := box8434_1_gram14_leftRows.map Grid.ofRows
private theorem box8434_1_gram14_left_eq : splitChild? row8434Orientation.signs box8434_1_gram14_run0 0 0 1 7 (40522563336824) false = box8434_1_gram14_left := by decide +kernel

private def box8434_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram14_run0 0 0 1 7 (40522563336824) true).map Grid.toRows)
private def box8434_1_gram14_right : Option (Grid 12) := box8434_1_gram14_rightRows.map Grid.ofRows
private theorem box8434_1_gram14_right_eq : splitChild? row8434Orientation.signs box8434_1_gram14_run0 0 0 1 7 (40522563336824) true = box8434_1_gram14_right := by decide +kernel

private def box8434_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram14_left.bind (run row8434Orientation.signs 32 0xb09590745062605250a16591b971b0716071b041617051b9b187b0a5b1746174a07450627691659160716170b487648791a4a17461746074704376914371407187417031))).map Grid.toRows)
private def box8434_1_gram15_run0 : Option (Grid 12) := box8434_1_gram15_run0Rows.map Grid.ofRows
private theorem box8434_1_gram15_run0_eq : (box8434_1_gram14_left.bind (run row8434Orientation.signs 32 0xb09590745062605250a16591b971b0716071b041617051b9b187b0a5b1746174a07450627691659160716170b487648791a4a17461746074704376914371407187417031)) = box8434_1_gram15_run0 := by decide +kernel

private def box8434_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram15_run0.bind (run row8434Orientation.signs 2 0xb0959074))).map Grid.toRows)
private def box8434_1_gram15_run32 : Option (Grid 12) := box8434_1_gram15_run32Rows.map Grid.ofRows
private theorem box8434_1_gram15_run32_eq : (box8434_1_gram15_run0.bind (run row8434Orientation.signs 2 0xb0959074)) = box8434_1_gram15_run32 := by decide +kernel

private theorem box8434_1_gram15_run : box8434_1_gram14_left.bind (run row8434Orientation.signs 34 0xb09590745062605250a16591b971b0716071b041617051b9b187b0a5b1746174a07450627691659160716170b487648791a4a17461746074704376914371407187417031) = box8434_1_gram15_run32 :=
  run_from_eq row8434Orientation.signs 32 2 0xb09590745062605250a16591b971b0716071b041617051b9b187b0a5b1746174a07450627691659160716170b487648791a4a17461746074704376914371407187417031 box8434_1_gram15_run0_eq (box8434_1_gram15_run32_eq)

def box8434_1_gram15 : Tree 12 := .close 34 0xb09590745062605250a16591b971b0716071b041617051b9b187b0a5b1746174a07450627691659160716170b487648791a4a17461746074704376914371407187417031
private theorem box8434_1_gram15_checked : box8434_1_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box8434_1_gram15_run (by decide +kernel)

private def box8434_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram14_right.bind (run row8434Orientation.signs 15 0x54a054707540506250a165916071617061a891a4a174a074769140717031))).map Grid.toRows)
private def box8434_1_gram16_run0 : Option (Grid 12) := box8434_1_gram16_run0Rows.map Grid.ofRows
private theorem box8434_1_gram16_run0_eq : (box8434_1_gram14_right.bind (run row8434Orientation.signs 15 0x54a054707540506250a165916071617061a891a4a174a074769140717031)) = box8434_1_gram16_run0 := by decide +kernel

private theorem box8434_1_gram16_run : box8434_1_gram14_right.bind (run row8434Orientation.signs 15 0x54a054707540506250a165916071617061a891a4a174a074769140717031) = box8434_1_gram16_run0 :=
  box8434_1_gram16_run0_eq

def box8434_1_gram16 : Tree 12 := .close 15 0x54a054707540506250a165916071617061a891a4a174a074769140717031
private theorem box8434_1_gram16_checked : box8434_1_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box8434_1_gram16_run (by decide +kernel)

def box8434_1_gram14 : Tree 12 := .split 1 0x61a8 1 7 (40522563336824) box8434_1_gram15 box8434_1_gram16
private theorem box8434_1_gram14_checked : box8434_1_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box8434_1_gram14_run box8434_1_gram14_left_eq box8434_1_gram14_right_eq box8434_1_gram15_checked box8434_1_gram16_checked

private def box8434_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram13_right.bind (run row8434Orientation.signs 10 0x659151b9b184b1746174769161a8b48764878741))).map Grid.toRows)
private def box8434_1_gram17_run0 : Option (Grid 12) := box8434_1_gram17_run0Rows.map Grid.ofRows
private theorem box8434_1_gram17_run0_eq : (box8434_1_gram13_right.bind (run row8434Orientation.signs 10 0x659151b9b184b1746174769161a8b48764878741)) = box8434_1_gram17_run0 := by decide +kernel

private theorem box8434_1_gram17_run : box8434_1_gram13_right.bind (run row8434Orientation.signs 10 0x659151b9b184b1746174769161a8b48764878741) = box8434_1_gram17_run0 :=
  box8434_1_gram17_run0_eq

private def box8434_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram17_run0 0 0 1 7 (40522563336824) false).map Grid.toRows)
private def box8434_1_gram17_left : Option (Grid 12) := box8434_1_gram17_leftRows.map Grid.ofRows
private theorem box8434_1_gram17_left_eq : splitChild? row8434Orientation.signs box8434_1_gram17_run0 0 0 1 7 (40522563336824) false = box8434_1_gram17_left := by decide +kernel

private def box8434_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram17_run0 0 0 1 7 (40522563336824) true).map Grid.toRows)
private def box8434_1_gram17_right : Option (Grid 12) := box8434_1_gram17_rightRows.map Grid.ofRows
private theorem box8434_1_gram17_right_eq : splitChild? row8434Orientation.signs box8434_1_gram17_run0 0 0 1 7 (40522563336824) true = box8434_1_gram17_right := by decide +kernel

private def box8434_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram17_left.bind (run row8434Orientation.signs 4 0x71b8b184b4718741))).map Grid.toRows)
private def box8434_1_gram18_run0 : Option (Grid 12) := box8434_1_gram18_run0Rows.map Grid.ofRows
private theorem box8434_1_gram18_run0_eq : (box8434_1_gram17_left.bind (run row8434Orientation.signs 4 0x71b8b184b4718741)) = box8434_1_gram18_run0 := by decide +kernel

private theorem box8434_1_gram18_run : box8434_1_gram17_left.bind (run row8434Orientation.signs 4 0x71b8b184b4718741) = box8434_1_gram18_run0 :=
  box8434_1_gram18_run0_eq

def box8434_1_gram18 : Tree 12 := .close 4 0x71b8b184b4718741
private theorem box8434_1_gram18_checked : box8434_1_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box8434_1_gram18_run (by decide +kernel)

private def box8434_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram17_right.bind (run row8434Orientation.signs 9 0x54a054707540a07450745062607140717031))).map Grid.toRows)
private def box8434_1_gram19_run0 : Option (Grid 12) := box8434_1_gram19_run0Rows.map Grid.ofRows
private theorem box8434_1_gram19_run0_eq : (box8434_1_gram17_right.bind (run row8434Orientation.signs 9 0x54a054707540a07450745062607140717031)) = box8434_1_gram19_run0 := by decide +kernel

private theorem box8434_1_gram19_run : box8434_1_gram17_right.bind (run row8434Orientation.signs 9 0x54a054707540a07450745062607140717031) = box8434_1_gram19_run0 :=
  box8434_1_gram19_run0_eq

def box8434_1_gram19 : Tree 12 := .close 9 0x54a054707540a07450745062607140717031
private theorem box8434_1_gram19_checked : box8434_1_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box8434_1_gram19_run (by decide +kernel)

def box8434_1_gram17 : Tree 12 := .split 10 0x659151b9b184b1746174769161a8b48764878741 1 7 (40522563336824) box8434_1_gram18 box8434_1_gram19
private theorem box8434_1_gram17_checked : box8434_1_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box8434_1_gram17_run box8434_1_gram17_left_eq box8434_1_gram17_right_eq box8434_1_gram18_checked box8434_1_gram19_checked

def box8434_1_gram13 : Tree 12 := .split 6 0xa04161a991a451a4a174a197 1 8 (163635633136739) box8434_1_gram14 box8434_1_gram17
private theorem box8434_1_gram13_checked : box8434_1_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box8434_1_gram13_run box8434_1_gram13_left_eq box8434_1_gram13_right_eq box8434_1_gram14_checked box8434_1_gram17_checked

private def box8434_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram12_right.bind (run row8434Orientation.signs 29 0x53a9a397a09791a451a49374a174a07490745074407170314031a0977143437190717143437170317143437190414031a19793a4917471434371))).map Grid.toRows)
private def box8434_1_gram20_run0 : Option (Grid 12) := box8434_1_gram20_run0Rows.map Grid.ofRows
private theorem box8434_1_gram20_run0_eq : (box8434_1_gram12_right.bind (run row8434Orientation.signs 29 0x53a9a397a09791a451a49374a174a07490745074407170314031a0977143437190717143437170317143437190414031a19793a4917471434371)) = box8434_1_gram20_run0 := by decide +kernel

private theorem box8434_1_gram20_run : box8434_1_gram12_right.bind (run row8434Orientation.signs 29 0x53a9a397a09791a451a49374a174a07490745074407170314031a0977143437190717143437170317143437190414031a19793a4917471434371) = box8434_1_gram20_run0 :=
  box8434_1_gram20_run0_eq

private def box8434_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram20_run0 0 0 1 8 (163635633136739) false).map Grid.toRows)
private def box8434_1_gram20_left : Option (Grid 12) := box8434_1_gram20_leftRows.map Grid.ofRows
private theorem box8434_1_gram20_left_eq : splitChild? row8434Orientation.signs box8434_1_gram20_run0 0 0 1 8 (163635633136739) false = box8434_1_gram20_left := by decide +kernel

private def box8434_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram20_run0 0 0 1 8 (163635633136739) true).map Grid.toRows)
private def box8434_1_gram20_right : Option (Grid 12) := box8434_1_gram20_rightRows.map Grid.ofRows
private theorem box8434_1_gram20_right_eq : splitChild? row8434Orientation.signs box8434_1_gram20_run0 0 0 1 8 (163635633136739) true = box8434_1_gram20_right := by decide +kernel

private def box8434_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram20_left.bind (run row8434Orientation.signs 3 0x769161a86184))).map Grid.toRows)
private def box8434_1_gram21_run0 : Option (Grid 12) := box8434_1_gram21_run0Rows.map Grid.ofRows
private theorem box8434_1_gram21_run0_eq : (box8434_1_gram20_left.bind (run row8434Orientation.signs 3 0x769161a86184)) = box8434_1_gram21_run0 := by decide +kernel

private theorem box8434_1_gram21_run : box8434_1_gram20_left.bind (run row8434Orientation.signs 3 0x769161a86184) = box8434_1_gram21_run0 :=
  box8434_1_gram21_run0_eq

private def box8434_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram21_run0 0 0 1 8 (143190072228919) false).map Grid.toRows)
private def box8434_1_gram21_left : Option (Grid 12) := box8434_1_gram21_leftRows.map Grid.ofRows
private theorem box8434_1_gram21_left_eq : splitChild? row8434Orientation.signs box8434_1_gram21_run0 0 0 1 8 (143190072228919) false = box8434_1_gram21_left := by decide +kernel

private def box8434_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram21_run0 0 0 1 8 (143190072228919) true).map Grid.toRows)
private def box8434_1_gram21_right : Option (Grid 12) := box8434_1_gram21_rightRows.map Grid.ofRows
private theorem box8434_1_gram21_right_eq : splitChild? row8434Orientation.signs box8434_1_gram21_run0 0 0 1 8 (143190072228919) true = box8434_1_gram21_right := by decide +kernel

private def box8434_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram21_left.bind (run row8434Orientation.signs 10 0x745054a75062659151a0754050626591607161a8))).map Grid.toRows)
private def box8434_1_gram22_run0 : Option (Grid 12) := box8434_1_gram22_run0Rows.map Grid.ofRows
private theorem box8434_1_gram22_run0_eq : (box8434_1_gram21_left.bind (run row8434Orientation.signs 10 0x745054a75062659151a0754050626591607161a8)) = box8434_1_gram22_run0 := by decide +kernel

private theorem box8434_1_gram22_run : box8434_1_gram21_left.bind (run row8434Orientation.signs 10 0x745054a75062659151a0754050626591607161a8) = box8434_1_gram22_run0 :=
  box8434_1_gram22_run0_eq

def box8434_1_gram22 : Tree 12 := .close 10 0x745054a75062659151a0754050626591607161a8
private theorem box8434_1_gram22_checked : box8434_1_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box8434_1_gram22_run (by decide +kernel)

private def box8434_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram21_right.bind (run row8434Orientation.signs 13 0x745054a350626591607151a05320506276916591607161a8a841))).map Grid.toRows)
private def box8434_1_gram23_run0 : Option (Grid 12) := box8434_1_gram23_run0Rows.map Grid.ofRows
private theorem box8434_1_gram23_run0_eq : (box8434_1_gram21_right.bind (run row8434Orientation.signs 13 0x745054a350626591607151a05320506276916591607161a8a841)) = box8434_1_gram23_run0 := by decide +kernel

private theorem box8434_1_gram23_run : box8434_1_gram21_right.bind (run row8434Orientation.signs 13 0x745054a350626591607151a05320506276916591607161a8a841) = box8434_1_gram23_run0 :=
  box8434_1_gram23_run0_eq

def box8434_1_gram23 : Tree 12 := .close 13 0x745054a350626591607151a05320506276916591607161a8a841
private theorem box8434_1_gram23_checked : box8434_1_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box8434_1_gram23_run (by decide +kernel)

def box8434_1_gram21 : Tree 12 := .split 3 0x769161a86184 1 8 (143190072228919) box8434_1_gram22 box8434_1_gram23
private theorem box8434_1_gram21_checked : box8434_1_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box8434_1_gram21_run box8434_1_gram21_left_eq box8434_1_gram21_right_eq box8434_1_gram22_checked box8434_1_gram23_checked

private def box8434_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram20_right.bind (run row8434Orientation.signs 5 0x769151b961a8b1846184))).map Grid.toRows)
private def box8434_1_gram24_run0 : Option (Grid 12) := box8434_1_gram24_run0Rows.map Grid.ofRows
private theorem box8434_1_gram24_run0_eq : (box8434_1_gram20_right.bind (run row8434Orientation.signs 5 0x769151b961a8b1846184)) = box8434_1_gram24_run0 := by decide +kernel

private theorem box8434_1_gram24_run : box8434_1_gram20_right.bind (run row8434Orientation.signs 5 0x769151b961a8b1846184) = box8434_1_gram24_run0 :=
  box8434_1_gram24_run0_eq

private def box8434_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram24_run0 0 0 1 8 (184081194044559) false).map Grid.toRows)
private def box8434_1_gram24_left : Option (Grid 12) := box8434_1_gram24_leftRows.map Grid.ofRows
private theorem box8434_1_gram24_left_eq : splitChild? row8434Orientation.signs box8434_1_gram24_run0 0 0 1 8 (184081194044559) false = box8434_1_gram24_left := by decide +kernel

private def box8434_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram24_run0 0 0 1 8 (184081194044559) true).map Grid.toRows)
private def box8434_1_gram24_right : Option (Grid 12) := box8434_1_gram24_rightRows.map Grid.ofRows
private theorem box8434_1_gram24_right_eq : splitChild? row8434Orientation.signs box8434_1_gram24_run0 0 0 1 8 (184081194044559) true = box8434_1_gram24_right := by decide +kernel

private def box8434_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram24_left.bind (run row8434Orientation.signs 20 0x705454a35062659151a0754053405310507450626591607151a07540506276916591607161a8a841))).map Grid.toRows)
private def box8434_1_gram25_run0 : Option (Grid 12) := box8434_1_gram25_run0Rows.map Grid.ofRows
private theorem box8434_1_gram25_run0_eq : (box8434_1_gram24_left.bind (run row8434Orientation.signs 20 0x705454a35062659151a0754053405310507450626591607151a07540506276916591607161a8a841)) = box8434_1_gram25_run0 := by decide +kernel

private theorem box8434_1_gram25_run : box8434_1_gram24_left.bind (run row8434Orientation.signs 20 0x705454a35062659151a0754053405310507450626591607151a07540506276916591607161a8a841) = box8434_1_gram25_run0 :=
  box8434_1_gram25_run0_eq

def box8434_1_gram25 : Tree 12 := .close 20 0x705454a35062659151a0754053405310507450626591607151a07540506276916591607161a8a841
private theorem box8434_1_gram25_checked : box8434_1_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box8434_1_gram25_run (by decide +kernel)

private theorem box8434_1_gram26_run : box8434_1_gram24_right.bind (run row8434Orientation.signs 0 0x0) = box8434_1_gram24_right :=
  run_from_zero row8434Orientation.signs 0 box8434_1_gram24_right

private def box8434_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram24_right 0 0 1 7 (86802352163773) false).map Grid.toRows)
private def box8434_1_gram26_left : Option (Grid 12) := box8434_1_gram26_leftRows.map Grid.ofRows
private theorem box8434_1_gram26_left_eq : splitChild? row8434Orientation.signs box8434_1_gram24_right 0 0 1 7 (86802352163773) false = box8434_1_gram26_left := by decide +kernel

private def box8434_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_1_gram24_right 0 0 1 7 (86802352163773) true).map Grid.toRows)
private def box8434_1_gram26_right : Option (Grid 12) := box8434_1_gram26_rightRows.map Grid.ofRows
private theorem box8434_1_gram26_right_eq : splitChild? row8434Orientation.signs box8434_1_gram24_right 0 0 1 7 (86802352163773) true = box8434_1_gram26_right := by decide +kernel

private def box8434_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram26_left.bind (run row8434Orientation.signs 16 0x60526591509151a091a451a4a1746174a0749074607450747691647140717031))).map Grid.toRows)
private def box8434_1_gram27_run0 : Option (Grid 12) := box8434_1_gram27_run0Rows.map Grid.ofRows
private theorem box8434_1_gram27_run0_eq : (box8434_1_gram26_left.bind (run row8434Orientation.signs 16 0x60526591509151a091a451a4a1746174a0749074607450747691647140717031)) = box8434_1_gram27_run0 := by decide +kernel

private theorem box8434_1_gram27_run : box8434_1_gram26_left.bind (run row8434Orientation.signs 16 0x60526591509151a091a451a4a1746174a0749074607450747691647140717031) = box8434_1_gram27_run0 :=
  box8434_1_gram27_run0_eq

def box8434_1_gram27 : Tree 12 := .close 16 0x60526591509151a091a451a4a1746174a0749074607450747691647140717031
private theorem box8434_1_gram27_checked : box8434_1_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box8434_1_gram27_run (by decide +kernel)

private def box8434_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_1_gram26_right.bind (run row8434Orientation.signs 16 0x60526591609150919071703151a061a8a09791a451a4a1747143437190717031))).map Grid.toRows)
private def box8434_1_gram28_run0 : Option (Grid 12) := box8434_1_gram28_run0Rows.map Grid.ofRows
private theorem box8434_1_gram28_run0_eq : (box8434_1_gram26_right.bind (run row8434Orientation.signs 16 0x60526591609150919071703151a061a8a09791a451a4a1747143437190717031)) = box8434_1_gram28_run0 := by decide +kernel

private theorem box8434_1_gram28_run : box8434_1_gram26_right.bind (run row8434Orientation.signs 16 0x60526591609150919071703151a061a8a09791a451a4a1747143437190717031) = box8434_1_gram28_run0 :=
  box8434_1_gram28_run0_eq

def box8434_1_gram28 : Tree 12 := .close 16 0x60526591609150919071703151a061a8a09791a451a4a1747143437190717031
private theorem box8434_1_gram28_checked : box8434_1_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box8434_1_gram28_run (by decide +kernel)

def box8434_1_gram26 : Tree 12 := .split 0 0x0 1 7 (86802352163773) box8434_1_gram27 box8434_1_gram28
private theorem box8434_1_gram26_checked : box8434_1_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box8434_1_gram26_run box8434_1_gram26_left_eq box8434_1_gram26_right_eq box8434_1_gram27_checked box8434_1_gram28_checked

def box8434_1_gram24 : Tree 12 := .split 5 0x769151b961a8b1846184 1 8 (184081194044559) box8434_1_gram25 box8434_1_gram26
private theorem box8434_1_gram24_checked : box8434_1_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box8434_1_gram24_run box8434_1_gram24_left_eq box8434_1_gram24_right_eq box8434_1_gram25_checked box8434_1_gram26_checked

def box8434_1_gram20 : Tree 12 := .split 29 0x53a9a397a09791a451a49374a174a07490745074407170314031a0977143437190717143437170317143437190414031a19793a4917471434371 1 8 (163635633136739) box8434_1_gram21 box8434_1_gram24
private theorem box8434_1_gram20_checked : box8434_1_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box8434_1_gram20_run box8434_1_gram20_left_eq box8434_1_gram20_right_eq box8434_1_gram21_checked box8434_1_gram24_checked

def box8434_1_gram12 : Tree 12 := .split 1 0xb184 1 7 (66364392444008) box8434_1_gram13 box8434_1_gram20
private theorem box8434_1_gram12_checked : box8434_1_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_1_gram12_run box8434_1_gram12_left_eq box8434_1_gram12_right_eq box8434_1_gram13_checked box8434_1_gram20_checked

def box8434_1_gram0 : Tree 12 := .split 17 0x61202130321075b954b976a864a887a6ba9598748374817480747143403121303210 1 8 (122744511321100) box8434_1_gram1 box8434_1_gram12
private theorem box8434_1_gram0_checked : box8434_1_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_1_start = true :=
  Tree.checkToFrom_split_eq box8434_1_gram0_run box8434_1_gram0_left_eq box8434_1_gram0_right_eq box8434_1_gram1_checked box8434_1_gram12_checked

def box8434_1 : CoherenceTree 12 := .box box8434_1_gram0

theorem box8434_1_checked : box8434_1.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box8434_1_gram0)
    box8434_1_start_eq box8434_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
