module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27973_11_start : Option (Grid 12) := box27973_11_startRows.map Grid.ofRows
private theorem box27973_11_start_eq : (some (angleStart row27973Pattern row27973Cuts (208221114021707, 208590549928640))) = box27973_11_start := by decide +kernel

private def box27973_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_start.bind (run row27973Orientation.signs 3 0x321085ba5263))).map Grid.toRows)
private def box27973_11_gram0_run0 : Option (Grid 12) := box27973_11_gram0_run0Rows.map Grid.ofRows
private theorem box27973_11_gram0_run0_eq : (box27973_11_start.bind (run row27973Orientation.signs 3 0x321085ba5263)) = box27973_11_gram0_run0 := by decide +kernel

private theorem box27973_11_gram0_run : box27973_11_start.bind (run row27973Orientation.signs 3 0x321085ba5263) = box27973_11_gram0_run0 :=
  box27973_11_gram0_run0_eq

private def box27973_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram0_run0 0 0 1 9 (115751212583107) false).map Grid.toRows)
private def box27973_11_gram0_left : Option (Grid 12) := box27973_11_gram0_leftRows.map Grid.ofRows
private theorem box27973_11_gram0_left_eq : splitChild? row27973Orientation.signs box27973_11_gram0_run0 0 0 1 9 (115751212583107) false = box27973_11_gram0_left := by decide +kernel

private def box27973_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram0_run0 0 0 1 9 (115751212583107) true).map Grid.toRows)
private def box27973_11_gram0_right : Option (Grid 12) := box27973_11_gram0_rightRows.map Grid.ofRows
private theorem box27973_11_gram0_right_eq : splitChild? row27973Orientation.signs box27973_11_gram0_run0 0 0 1 9 (115751212583107) true = box27973_11_gram0_right := by decide +kernel

private theorem box27973_11_gram1_run : box27973_11_gram0_left.bind (run row27973Orientation.signs 0 0x0) = box27973_11_gram0_left :=
  run_from_zero row27973Orientation.signs 0 box27973_11_gram0_left

private def box27973_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram0_left 0 0 5 9 (-100440420317675) false).map Grid.toRows)
private def box27973_11_gram1_left : Option (Grid 12) := box27973_11_gram1_leftRows.map Grid.ofRows
private theorem box27973_11_gram1_left_eq : splitChild? row27973Orientation.signs box27973_11_gram0_left 0 0 5 9 (-100440420317675) false = box27973_11_gram1_left := by decide +kernel

private def box27973_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram0_left 0 0 5 9 (-100440420317675) true).map Grid.toRows)
private def box27973_11_gram1_right : Option (Grid 12) := box27973_11_gram1_rightRows.map Grid.ofRows
private theorem box27973_11_gram1_right_eq : splitChild? row27973Orientation.signs box27973_11_gram0_left 0 0 5 9 (-100440420317675) true = box27973_11_gram1_right := by decide +kernel

private theorem box27973_11_gram2_run : box27973_11_gram1_left.bind (run row27973Orientation.signs 0 0x0) = box27973_11_gram1_left :=
  run_from_zero row27973Orientation.signs 0 box27973_11_gram1_left

private def box27973_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram1_left 0 0 1 9 (73201915044437) false).map Grid.toRows)
private def box27973_11_gram2_left : Option (Grid 12) := box27973_11_gram2_leftRows.map Grid.ofRows
private theorem box27973_11_gram2_left_eq : splitChild? row27973Orientation.signs box27973_11_gram1_left 0 0 1 9 (73201915044437) false = box27973_11_gram2_left := by decide +kernel

private def box27973_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram1_left 0 0 1 9 (73201915044437) true).map Grid.toRows)
private def box27973_11_gram2_right : Option (Grid 12) := box27973_11_gram2_rightRows.map Grid.ofRows
private theorem box27973_11_gram2_right_eq : splitChild? row27973Orientation.signs box27973_11_gram1_left 0 0 1 9 (73201915044437) true = box27973_11_gram2_right := by decide +kernel

private def box27973_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram2_left.bind (run row27973Orientation.signs 27 0x605450616190642060b950b9b098b695618390836042b0914091b0819451954198319031803186b9b69581939583918398b180919831))).map Grid.toRows)
private def box27973_11_gram3_run0 : Option (Grid 12) := box27973_11_gram3_run0Rows.map Grid.ofRows
private theorem box27973_11_gram3_run0_eq : (box27973_11_gram2_left.bind (run row27973Orientation.signs 27 0x605450616190642060b950b9b098b695618390836042b0914091b0819451954198319031803186b9b69581939583918398b180919831)) = box27973_11_gram3_run0 := by decide +kernel

private theorem box27973_11_gram3_run : box27973_11_gram2_left.bind (run row27973Orientation.signs 27 0x605450616190642060b950b9b098b695618390836042b0914091b0819451954198319031803186b9b69581939583918398b180919831) = box27973_11_gram3_run0 :=
  box27973_11_gram3_run0_eq

def box27973_11_gram3 : Tree 12 := .close 27 0x605450616190642060b950b9b098b695618390836042b0914091b0819451954198319031803186b9b69581939583918398b180919831
private theorem box27973_11_gram3_checked : box27973_11_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27973_11_gram3_run (by decide +kernel)

private def box27973_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram2_right.bind (run row27973Orientation.signs 32 0x5296215443524251534140319240213032105296215443524251403192402130321052962154435242515341403192402130321021544352425153414031213032105296215443524251534192402130321021544352425121303210215442512130321021303210213032102154213052969240b69543914091945195419031))).map Grid.toRows)
private def box27973_11_gram4_run0 : Option (Grid 12) := box27973_11_gram4_run0Rows.map Grid.ofRows
private theorem box27973_11_gram4_run0_eq : (box27973_11_gram2_right.bind (run row27973Orientation.signs 32 0x5296215443524251534140319240213032105296215443524251403192402130321052962154435242515341403192402130321021544352425153414031213032105296215443524251534192402130321021544352425121303210215442512130321021303210213032102154213052969240b69543914091945195419031)) = box27973_11_gram4_run0 := by decide +kernel

private def box27973_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram4_run0.bind (run row27973Orientation.signs 32 0x52962154435242515341403192402130321052962154435242514031924021303210529621544352425153414031924021303210215443524251534140312130))).map Grid.toRows)
private def box27973_11_gram4_run32 : Option (Grid 12) := box27973_11_gram4_run32Rows.map Grid.ofRows
private theorem box27973_11_gram4_run32_eq : (box27973_11_gram4_run0.bind (run row27973Orientation.signs 32 0x52962154435242515341403192402130321052962154435242514031924021303210529621544352425153414031924021303210215443524251534140312130)) = box27973_11_gram4_run32 := by decide +kernel

private theorem box27973_11_gram4_run : box27973_11_gram2_right.bind (run row27973Orientation.signs 64 0x5296215443524251534140319240213032105296215443524251403192402130321052962154435242515341403192402130321021544352425153414031213032105296215443524251534192402130321021544352425121303210215442512130321021303210213032102154213052969240b69543914091945195419031) = box27973_11_gram4_run32 :=
  run_from_eq row27973Orientation.signs 32 32 0x5296215443524251534140319240213032105296215443524251403192402130321052962154435242515341403192402130321021544352425153414031213032105296215443524251534192402130321021544352425121303210215442512130321021303210213032102154213052969240b69543914091945195419031 box27973_11_gram4_run0_eq (box27973_11_gram4_run32_eq)

private def box27973_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram4_run32 0 0 1 9 (94476563813772) false).map Grid.toRows)
private def box27973_11_gram4_left : Option (Grid 12) := box27973_11_gram4_leftRows.map Grid.ofRows
private theorem box27973_11_gram4_left_eq : splitChild? row27973Orientation.signs box27973_11_gram4_run32 0 0 1 9 (94476563813772) false = box27973_11_gram4_left := by decide +kernel

private def box27973_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram4_run32 0 0 1 9 (94476563813772) true).map Grid.toRows)
private def box27973_11_gram4_right : Option (Grid 12) := box27973_11_gram4_rightRows.map Grid.ofRows
private theorem box27973_11_gram4_right_eq : splitChild? row27973Orientation.signs box27973_11_gram4_run32 0 0 1 9 (94476563813772) true = box27973_11_gram4_right := by decide +kernel

private def box27973_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram4_left.bind (run row27973Orientation.signs 28 0x406550424251502121909240642060b95296b6959265b0652154425352435062435260424391b09150914091945195415341903192403210))).map Grid.toRows)
private def box27973_11_gram5_run0 : Option (Grid 12) := box27973_11_gram5_run0Rows.map Grid.ofRows
private theorem box27973_11_gram5_run0_eq : (box27973_11_gram4_left.bind (run row27973Orientation.signs 28 0x406550424251502121909240642060b95296b6959265b0652154425352435062435260424391b09150914091945195415341903192403210)) = box27973_11_gram5_run0 := by decide +kernel

private theorem box27973_11_gram5_run : box27973_11_gram4_left.bind (run row27973Orientation.signs 28 0x406550424251502121909240642060b95296b6959265b0652154425352435062435260424391b09150914091945195415341903192403210) = box27973_11_gram5_run0 :=
  box27973_11_gram5_run0_eq

def box27973_11_gram5 : Tree 12 := .close 28 0x406550424251502121909240642060b95296b6959265b0652154425352435062435260424391b09150914091945195415341903192403210
private theorem box27973_11_gram5_checked : box27973_11_gram5.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27973_11_gram5_run (by decide +kernel)

private def box27973_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram4_right.bind (run row27973Orientation.signs 5 0x53424391945194313210))).map Grid.toRows)
private def box27973_11_gram6_run0 : Option (Grid 12) := box27973_11_gram6_run0Rows.map Grid.ofRows
private theorem box27973_11_gram6_run0_eq : (box27973_11_gram4_right.bind (run row27973Orientation.signs 5 0x53424391945194313210)) = box27973_11_gram6_run0 := by decide +kernel

private theorem box27973_11_gram6_run : box27973_11_gram4_right.bind (run row27973Orientation.signs 5 0x53424391945194313210) = box27973_11_gram6_run0 :=
  box27973_11_gram6_run0_eq

def box27973_11_gram6 : Tree 12 := .close 5 0x53424391945194313210
private theorem box27973_11_gram6_checked : box27973_11_gram6.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27973_11_gram6_run (by decide +kernel)

def box27973_11_gram4 : Tree 12 := .split 64 0x5296215443524251534140319240213032105296215443524251403192402130321052962154435242515341403192402130321021544352425153414031213032105296215443524251534192402130321021544352425121303210215442512130321021303210213032102154213052969240b69543914091945195419031 1 9 (94476563813772) box27973_11_gram5 box27973_11_gram6
private theorem box27973_11_gram4_checked : box27973_11_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27973_11_gram4_run box27973_11_gram4_left_eq box27973_11_gram4_right_eq box27973_11_gram5_checked box27973_11_gram6_checked

def box27973_11_gram2 : Tree 12 := .split 0 0x0 1 9 (73201915044437) box27973_11_gram3 box27973_11_gram4
private theorem box27973_11_gram2_checked : box27973_11_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27973_11_gram2_run box27973_11_gram2_left_eq box27973_11_gram2_right_eq box27973_11_gram3_checked box27973_11_gram4_checked

private def box27973_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram1_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_11_gram7_run0 : Option (Grid 12) := box27973_11_gram7_run0Rows.map Grid.ofRows
private theorem box27973_11_gram7_run0_eq : (box27973_11_gram1_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_11_gram7_run0 := by decide +kernel

private theorem box27973_11_gram7_run : box27973_11_gram1_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_11_gram7_run0 :=
  box27973_11_gram7_run0_eq

private def box27973_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram7_run0 0 0 1 9 (73201915044437) false).map Grid.toRows)
private def box27973_11_gram7_left : Option (Grid 12) := box27973_11_gram7_leftRows.map Grid.ofRows
private theorem box27973_11_gram7_left_eq : splitChild? row27973Orientation.signs box27973_11_gram7_run0 0 0 1 9 (73201915044437) false = box27973_11_gram7_left := by decide +kernel

private def box27973_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram7_run0 0 0 1 9 (73201915044437) true).map Grid.toRows)
private def box27973_11_gram7_right : Option (Grid 12) := box27973_11_gram7_rightRows.map Grid.ofRows
private theorem box27973_11_gram7_right_eq : splitChild? row27973Orientation.signs box27973_11_gram7_run0 0 0 1 9 (73201915044437) true = box27973_11_gram7_right := by decide +kernel

private def box27973_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram7_left.bind (run row27973Orientation.signs 32 0x645161906180642086b981b960b9b098b096b165918361839083604298b140919451645198318031b6906190426086b960b9b0989486b1658193918361839083604298b1409198318031b690619086b960b9b098b16581939183908398b1b0916190b16560424091619060b994866183b0836042409186b9b39894a79083b391b0919781b081945198319031803161b9b3988193918398b180919831))).map Grid.toRows)
private def box27973_11_gram8_run0 : Option (Grid 12) := box27973_11_gram8_run0Rows.map Grid.ofRows
private theorem box27973_11_gram8_run0_eq : (box27973_11_gram7_left.bind (run row27973Orientation.signs 32 0x645161906180642086b981b960b9b098b096b165918361839083604298b140919451645198318031b6906190426086b960b9b0989486b1658193918361839083604298b1409198318031b690619086b960b9b098b16581939183908398b1b0916190b16560424091619060b994866183b0836042409186b9b39894a79083b391b0919781b081945198319031803161b9b3988193918398b180919831)) = box27973_11_gram8_run0 := by decide +kernel

private def box27973_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram8_run0.bind (run row27973Orientation.signs 32 0x645161906180642086b981b960b9b098b096b165918361839083604298b140919451645198318031b6906190426086b960b9b0989486b1658193918361839083604298b1409198318031b690619086b960b9b098b165819391839083))).map Grid.toRows)
private def box27973_11_gram8_run32 : Option (Grid 12) := box27973_11_gram8_run32Rows.map Grid.ofRows
private theorem box27973_11_gram8_run32_eq : (box27973_11_gram8_run0.bind (run row27973Orientation.signs 32 0x645161906180642086b981b960b9b098b096b165918361839083604298b140919451645198318031b6906190426086b960b9b0989486b1658193918361839083604298b1409198318031b690619086b960b9b098b165819391839083)) = box27973_11_gram8_run32 := by decide +kernel

private def box27973_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram8_run32.bind (run row27973Orientation.signs 14 0x645161906180642086b981b960b9b098b096b1659183618390836042))).map Grid.toRows)
private def box27973_11_gram8_run64 : Option (Grid 12) := box27973_11_gram8_run64Rows.map Grid.ofRows
private theorem box27973_11_gram8_run64_eq : (box27973_11_gram8_run32.bind (run row27973Orientation.signs 14 0x645161906180642086b981b960b9b098b096b1659183618390836042)) = box27973_11_gram8_run64 := by decide +kernel

private theorem box27973_11_gram8_run : box27973_11_gram7_left.bind (run row27973Orientation.signs 78 0x645161906180642086b981b960b9b098b096b165918361839083604298b140919451645198318031b6906190426086b960b9b0989486b1658193918361839083604298b1409198318031b690619086b960b9b098b16581939183908398b1b0916190b16560424091619060b994866183b0836042409186b9b39894a79083b391b0919781b081945198319031803161b9b3988193918398b180919831) = box27973_11_gram8_run64 :=
  run_from_eq row27973Orientation.signs 32 46 0x645161906180642086b981b960b9b098b096b165918361839083604298b140919451645198318031b6906190426086b960b9b0989486b1658193918361839083604298b1409198318031b690619086b960b9b098b16581939183908398b1b0916190b16560424091619060b994866183b0836042409186b9b39894a79083b391b0919781b081945198319031803161b9b3988193918398b180919831 box27973_11_gram8_run0_eq (run_from_eq row27973Orientation.signs 32 14 0x645161906180642086b981b960b9b098b096b165918361839083604298b140919451645198318031b6906190426086b960b9b0989486b1658193918361839083604298b1409198318031b690619086b960b9b098b165819391839083 box27973_11_gram8_run32_eq (box27973_11_gram8_run64_eq))

def box27973_11_gram8 : Tree 12 := .close 78 0x645161906180642086b981b960b9b098b096b165918361839083604298b140919451645198318031b6906190426086b960b9b0989486b1658193918361839083604298b1409198318031b690619086b960b9b098b16581939183908398b1b0916190b16560424091619060b994866183b0836042409186b9b39894a79083b391b0919781b081945198319031803161b9b3988193918398b180919831
private theorem box27973_11_gram8_checked : box27973_11_gram8.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box27973_11_gram8_run (by decide +kernel)

private theorem box27973_11_gram9_run : box27973_11_gram7_right.bind (run row27973Orientation.signs 0 0x0) = box27973_11_gram7_right :=
  run_from_zero row27973Orientation.signs 0 box27973_11_gram7_right

private def box27973_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram7_right 0 0 5 9 (-63514290901067) false).map Grid.toRows)
private def box27973_11_gram9_left : Option (Grid 12) := box27973_11_gram9_leftRows.map Grid.ofRows
private theorem box27973_11_gram9_left_eq : splitChild? row27973Orientation.signs box27973_11_gram7_right 0 0 5 9 (-63514290901067) false = box27973_11_gram9_left := by decide +kernel

private def box27973_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram7_right 0 0 5 9 (-63514290901067) true).map Grid.toRows)
private def box27973_11_gram9_right : Option (Grid 12) := box27973_11_gram9_rightRows.map Grid.ofRows
private theorem box27973_11_gram9_right_eq : splitChild? row27973Orientation.signs box27973_11_gram7_right 0 0 5 9 (-63514290901067) true = box27973_11_gram9_right := by decide +kernel

private theorem box27973_11_gram10_run : box27973_11_gram9_left.bind (run row27973Orientation.signs 0 0x0) = box27973_11_gram9_left :=
  run_from_zero row27973Orientation.signs 0 box27973_11_gram9_left

private def box27973_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram9_left 0 0 1 9 (94476563813772) false).map Grid.toRows)
private def box27973_11_gram10_left : Option (Grid 12) := box27973_11_gram10_leftRows.map Grid.ofRows
private theorem box27973_11_gram10_left_eq : splitChild? row27973Orientation.signs box27973_11_gram9_left 0 0 1 9 (94476563813772) false = box27973_11_gram10_left := by decide +kernel

private def box27973_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram9_left 0 0 1 9 (94476563813772) true).map Grid.toRows)
private def box27973_11_gram10_right : Option (Grid 12) := box27973_11_gram10_rightRows.map Grid.ofRows
private theorem box27973_11_gram10_right_eq : splitChild? row27973Orientation.signs box27973_11_gram9_left 0 0 1 9 (94476563813772) true = box27973_11_gram10_right := by decide +kernel

private def box27973_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram10_left.bind (run row27973Orientation.signs 9 0x52969240a074b09170914091945197319031))).map Grid.toRows)
private def box27973_11_gram11_run0 : Option (Grid 12) := box27973_11_gram11_run0Rows.map Grid.ofRows
private theorem box27973_11_gram11_run0_eq : (box27973_11_gram10_left.bind (run row27973Orientation.signs 9 0x52969240a074b09170914091945197319031)) = box27973_11_gram11_run0 := by decide +kernel

private theorem box27973_11_gram11_run : box27973_11_gram10_left.bind (run row27973Orientation.signs 9 0x52969240a074b09170914091945197319031) = box27973_11_gram11_run0 :=
  box27973_11_gram11_run0_eq

private def box27973_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram11_run0 0 0 5 9 (-81977355609371) false).map Grid.toRows)
private def box27973_11_gram11_left : Option (Grid 12) := box27973_11_gram11_leftRows.map Grid.ofRows
private theorem box27973_11_gram11_left_eq : splitChild? row27973Orientation.signs box27973_11_gram11_run0 0 0 5 9 (-81977355609371) false = box27973_11_gram11_left := by decide +kernel

private def box27973_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram11_run0 0 0 5 9 (-81977355609371) true).map Grid.toRows)
private def box27973_11_gram11_right : Option (Grid 12) := box27973_11_gram11_rightRows.map Grid.ofRows
private theorem box27973_11_gram11_right_eq : splitChild? row27973Orientation.signs box27973_11_gram11_run0 0 0 5 9 (-81977355609371) true = box27973_11_gram11_right := by decide +kernel

private def box27973_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram11_left.bind (run row27973Orientation.signs 32 0x5142213032105296215442512130921032105296524021309210321021545042425152402130321050962154213060b95296b06550915041924032406042439140919451))).map Grid.toRows)
private def box27973_11_gram12_run0 : Option (Grid 12) := box27973_11_gram12_run0Rows.map Grid.ofRows
private theorem box27973_11_gram12_run0_eq : (box27973_11_gram11_left.bind (run row27973Orientation.signs 32 0x5142213032105296215442512130921032105296524021309210321021545042425152402130321050962154213060b95296b06550915041924032406042439140919451)) = box27973_11_gram12_run0 := by decide +kernel

private def box27973_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram12_run0.bind (run row27973Orientation.signs 2 0x51422130))).map Grid.toRows)
private def box27973_11_gram12_run32 : Option (Grid 12) := box27973_11_gram12_run32Rows.map Grid.ofRows
private theorem box27973_11_gram12_run32_eq : (box27973_11_gram12_run0.bind (run row27973Orientation.signs 2 0x51422130)) = box27973_11_gram12_run32 := by decide +kernel

private theorem box27973_11_gram12_run : box27973_11_gram11_left.bind (run row27973Orientation.signs 34 0x5142213032105296215442512130921032105296524021309210321021545042425152402130321050962154213060b95296b06550915041924032406042439140919451) = box27973_11_gram12_run32 :=
  run_from_eq row27973Orientation.signs 32 2 0x5142213032105296215442512130921032105296524021309210321021545042425152402130321050962154213060b95296b06550915041924032406042439140919451 box27973_11_gram12_run0_eq (box27973_11_gram12_run32_eq)

def box27973_11_gram12 : Tree 12 := .close 34 0x5142213032105296215442512130921032105296524021309210321021545042425152402130321050962154213060b95296b06550915041924032406042439140919451
private theorem box27973_11_gram12_checked : box27973_11_gram12.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27973_11_gram12_run (by decide +kernel)

private def box27973_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram11_right.bind (run row27973Orientation.signs 32 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a043509240213073b842976197b796529697a4a19471942154a0725042763243917091409194a0a24092405240324073b84297b7965296927697a47194a094a07243917091409194a0924097a47194a253a072763273917091409194a032505240529697a47194a253a0727091409194a032509240524063b997a4a072b3917091409194a05296b16597a4a253a072709140913250924094a75296619597a4a25343503250924061b994a7b695b395a395b195a095b36597a476535391509140919451))).map Grid.toRows)
private def box27973_11_gram13_run0 : Option (Grid 12) := box27973_11_gram13_run0Rows.map Grid.ofRows
private theorem box27973_11_gram13_run0_eq : (box27973_11_gram11_right.bind (run row27973Orientation.signs 32 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a043509240213073b842976197b796529697a4a19471942154a0725042763243917091409194a0a24092405240324073b84297b7965296927697a47194a094a07243917091409194a0924097a47194a253a072763273917091409194a032505240529697a47194a253a0727091409194a032509240524063b997a4a072b3917091409194a05296b16597a4a253a072709140913250924094a75296619597a4a25343503250924061b994a7b695b395a395b195a095b36597a476535391509140919451)) = box27973_11_gram13_run0 := by decide +kernel

private def box27973_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram13_run0.bind (run row27973Orientation.signs 32 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a043509240213073b842976197b796529697a4a19471942154a0725042763243917091409194a0a24092405240324073b84297b7965296927697a47194a094a07243917091409194a0924097a47194a253a072763273917091409194a032505240529697a47194a253a0727091409194a032509240524063b997a4a072b39170914091))).map Grid.toRows)
private def box27973_11_gram13_run32 : Option (Grid 12) := box27973_11_gram13_run32Rows.map Grid.ofRows
private theorem box27973_11_gram13_run32_eq : (box27973_11_gram13_run0.bind (run row27973Orientation.signs 32 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a043509240213073b842976197b796529697a4a19471942154a0725042763243917091409194a0a24092405240324073b84297b7965296927697a47194a094a07243917091409194a0924097a47194a253a072763273917091409194a032505240529697a47194a253a0727091409194a032509240524063b997a4a072b39170914091)) = box27973_11_gram13_run32 := by decide +kernel

private def box27973_11_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram13_run32.bind (run row27973Orientation.signs 32 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a043509240213073b842976197b796529697a4a19471942154a0725042763243917091409194a0a24092405240324073b84297b7965296927697a47194a094a0724391))).map Grid.toRows)
private def box27973_11_gram13_run64 : Option (Grid 12) := box27973_11_gram13_run64Rows.map Grid.ofRows
private theorem box27973_11_gram13_run64_eq : (box27973_11_gram13_run32.bind (run row27973Orientation.signs 32 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a043509240213073b842976197b796529697a4a19471942154a0725042763243917091409194a0a24092405240324073b84297b7965296927697a47194a094a0724391)) = box27973_11_gram13_run64 := by decide +kernel

private def box27973_11_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram13_run64.bind (run row27973Orientation.signs 32 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a04350))).map Grid.toRows)
private def box27973_11_gram13_run96 : Option (Grid 12) := box27973_11_gram13_run96Rows.map Grid.ofRows
private theorem box27973_11_gram13_run96_eq : (box27973_11_gram13_run64.bind (run row27973Orientation.signs 32 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a04350)) = box27973_11_gram13_run96 := by decide +kernel

private def box27973_11_gram13_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram13_run96.bind (run row27973Orientation.signs 13 0x92b7b297b796b29692a597a4a5749264526376327591b7815341))).map Grid.toRows)
private def box27973_11_gram13_run128 : Option (Grid 12) := box27973_11_gram13_run128Rows.map Grid.ofRows
private theorem box27973_11_gram13_run128_eq : (box27973_11_gram13_run96.bind (run row27973Orientation.signs 13 0x92b7b297b796b29692a597a4a5749264526376327591b7815341)) = box27973_11_gram13_run128 := by decide +kernel

private theorem box27973_11_gram13_run : box27973_11_gram11_right.bind (run row27973Orientation.signs 141 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a043509240213073b842976197b796529697a4a19471942154a0725042763243917091409194a0a24092405240324073b84297b7965296927697a47194a094a07243917091409194a0924097a47194a253a072763273917091409194a032505240529697a47194a253a0727091409194a032509240524063b997a4a072b3917091409194a05296b16597a4a253a072709140913250924094a75296619597a4a25343503250924061b994a7b695b395a395b195a095b36597a476535391509140919451) = box27973_11_gram13_run128 :=
  run_from_eq row27973Orientation.signs 32 109 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a043509240213073b842976197b796529697a4a19471942154a0725042763243917091409194a0a24092405240324073b84297b7965296927697a47194a094a07243917091409194a0924097a47194a253a072763273917091409194a032505240529697a47194a253a0727091409194a032509240524063b997a4a072b3917091409194a05296b16597a4a253a072709140913250924094a75296619597a4a25343503250924061b994a7b695b395a395b195a095b36597a476535391509140919451 box27973_11_gram13_run0_eq (run_from_eq row27973Orientation.signs 32 77 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a043509240213073b842976197b796529697a4a19471942154a0725042763243917091409194a0a24092405240324073b84297b7965296927697a47194a094a07243917091409194a0924097a47194a253a072763273917091409194a032505240529697a47194a253a0727091409194a032509240524063b997a4a072b39170914091 box27973_11_gram13_run32_eq (run_from_eq row27973Orientation.signs 32 45 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a043509240213073b842976197b796529697a4a19471942154a0725042763243917091409194a0a24092405240324073b84297b7965296927697a47194a094a0724391 box27973_11_gram13_run64_eq (run_from_eq row27973Orientation.signs 32 13 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a04350 box27973_11_gram13_run96_eq (box27973_11_gram13_run128_eq))))

def box27973_11_gram13 : Tree 12 := .close 141 0x92b7b297b796b29692a597a4a5749264526376327591b781534194a09450435032509240524076b975b963b973b8b3974297b7965296b395b16597a4759471945094a072504276327591439170914091b781a271534194a043509240213073b842976197b796529697a4a19471942154a0725042763243917091409194a0a24092405240324073b84297b7965296927697a47194a094a07243917091409194a0924097a47194a253a072763273917091409194a032505240529697a47194a253a0727091409194a032509240524063b997a4a072b3917091409194a05296b16597a4a253a072709140913250924094a75296619597a4a25343503250924061b994a7b695b395a395b195a095b36597a476535391509140919451
private theorem box27973_11_gram13_checked : box27973_11_gram13.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box27973_11_gram13_run (by decide +kernel)

def box27973_11_gram11 : Tree 12 := .split 9 0x52969240a074b09170914091945197319031 5 9 (-81977355609371) box27973_11_gram12 box27973_11_gram13
private theorem box27973_11_gram11_checked : box27973_11_gram11.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box27973_11_gram11_run box27973_11_gram11_left_eq box27973_11_gram11_right_eq box27973_11_gram12_checked box27973_11_gram13_checked

private def box27973_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram10_right.bind (run row27973Orientation.signs 21 0x60b9b06560b9b06560b9b06560b9b06560b9b06560b9b0655041604360424391b0915091409194519031))).map Grid.toRows)
private def box27973_11_gram14_run0 : Option (Grid 12) := box27973_11_gram14_run0Rows.map Grid.ofRows
private theorem box27973_11_gram14_run0_eq : (box27973_11_gram10_right.bind (run row27973Orientation.signs 21 0x60b9b06560b9b06560b9b06560b9b06560b9b06560b9b0655041604360424391b0915091409194519031)) = box27973_11_gram14_run0 := by decide +kernel

private theorem box27973_11_gram14_run : box27973_11_gram10_right.bind (run row27973Orientation.signs 21 0x60b9b06560b9b06560b9b06560b9b06560b9b06560b9b0655041604360424391b0915091409194519031) = box27973_11_gram14_run0 :=
  box27973_11_gram14_run0_eq

private def box27973_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram14_run0 0 0 5 9 (-81977355609371) false).map Grid.toRows)
private def box27973_11_gram14_left : Option (Grid 12) := box27973_11_gram14_leftRows.map Grid.ofRows
private theorem box27973_11_gram14_left_eq : splitChild? row27973Orientation.signs box27973_11_gram14_run0 0 0 5 9 (-81977355609371) false = box27973_11_gram14_left := by decide +kernel

private def box27973_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram14_run0 0 0 5 9 (-81977355609371) true).map Grid.toRows)
private def box27973_11_gram14_right : Option (Grid 12) := box27973_11_gram14_rightRows.map Grid.ofRows
private theorem box27973_11_gram14_right_eq : splitChild? row27973Orientation.signs box27973_11_gram14_run0 0 0 5 9 (-81977355609371) true = box27973_11_gram14_right := by decide +kernel

private def box27973_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram14_left.bind (run row27973Orientation.signs 10 0x3120325421544253529692403240439140919451))).map Grid.toRows)
private def box27973_11_gram15_run0 : Option (Grid 12) := box27973_11_gram15_run0Rows.map Grid.ofRows
private theorem box27973_11_gram15_run0_eq : (box27973_11_gram14_left.bind (run row27973Orientation.signs 10 0x3120325421544253529692403240439140919451)) = box27973_11_gram15_run0 := by decide +kernel

private theorem box27973_11_gram15_run : box27973_11_gram14_left.bind (run row27973Orientation.signs 10 0x3120325421544253529692403240439140919451) = box27973_11_gram15_run0 :=
  box27973_11_gram15_run0_eq

def box27973_11_gram15 : Tree 12 := .close 10 0x3120325421544253529692403240439140919451
private theorem box27973_11_gram15_checked : box27973_11_gram15.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box27973_11_gram15_run (by decide +kernel)

private def box27973_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram14_right.bind (run row27973Orientation.signs 12 0x60b9b091b064b46160b9b695b4956195b065604240919451))).map Grid.toRows)
private def box27973_11_gram16_run0 : Option (Grid 12) := box27973_11_gram16_run0Rows.map Grid.ofRows
private theorem box27973_11_gram16_run0_eq : (box27973_11_gram14_right.bind (run row27973Orientation.signs 12 0x60b9b091b064b46160b9b695b4956195b065604240919451)) = box27973_11_gram16_run0 := by decide +kernel

private theorem box27973_11_gram16_run : box27973_11_gram14_right.bind (run row27973Orientation.signs 12 0x60b9b091b064b46160b9b695b4956195b065604240919451) = box27973_11_gram16_run0 :=
  box27973_11_gram16_run0_eq

private def box27973_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram16_run0 0 0 1 9 (105113888198439) false).map Grid.toRows)
private def box27973_11_gram16_left : Option (Grid 12) := box27973_11_gram16_leftRows.map Grid.ofRows
private theorem box27973_11_gram16_left_eq : splitChild? row27973Orientation.signs box27973_11_gram16_run0 0 0 1 9 (105113888198439) false = box27973_11_gram16_left := by decide +kernel

private def box27973_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram16_run0 0 0 1 9 (105113888198439) true).map Grid.toRows)
private def box27973_11_gram16_right : Option (Grid 12) := box27973_11_gram16_rightRows.map Grid.ofRows
private theorem box27973_11_gram16_right_eq : splitChild? row27973Orientation.signs box27973_11_gram16_run0 0 0 1 9 (105113888198439) true = box27973_11_gram16_right := by decide +kernel

private def box27973_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram16_left.bind (run row27973Orientation.signs 10 0x60426451619060b9b0966042b091409194519031))).map Grid.toRows)
private def box27973_11_gram17_run0 : Option (Grid 12) := box27973_11_gram17_run0Rows.map Grid.ofRows
private theorem box27973_11_gram17_run0_eq : (box27973_11_gram16_left.bind (run row27973Orientation.signs 10 0x60426451619060b9b0966042b091409194519031)) = box27973_11_gram17_run0 := by decide +kernel

private theorem box27973_11_gram17_run : box27973_11_gram16_left.bind (run row27973Orientation.signs 10 0x60426451619060b9b0966042b091409194519031) = box27973_11_gram17_run0 :=
  box27973_11_gram17_run0_eq

def box27973_11_gram17 : Tree 12 := .close 10 0x60426451619060b9b0966042b091409194519031
private theorem box27973_11_gram17_checked : box27973_11_gram17.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27973_11_gram17_run (by decide +kernel)

private def box27973_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram16_right.bind (run row27973Orientation.signs 14 0x504240515260426060b9b0965096b0656042b0915091409194519031))).map Grid.toRows)
private def box27973_11_gram18_run0 : Option (Grid 12) := box27973_11_gram18_run0Rows.map Grid.ofRows
private theorem box27973_11_gram18_run0_eq : (box27973_11_gram16_right.bind (run row27973Orientation.signs 14 0x504240515260426060b9b0965096b0656042b0915091409194519031)) = box27973_11_gram18_run0 := by decide +kernel

private theorem box27973_11_gram18_run : box27973_11_gram16_right.bind (run row27973Orientation.signs 14 0x504240515260426060b9b0965096b0656042b0915091409194519031) = box27973_11_gram18_run0 :=
  box27973_11_gram18_run0_eq

def box27973_11_gram18 : Tree 12 := .close 14 0x504240515260426060b9b0965096b0656042b0915091409194519031
private theorem box27973_11_gram18_checked : box27973_11_gram18.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27973_11_gram18_run (by decide +kernel)

def box27973_11_gram16 : Tree 12 := .split 12 0x60b9b091b064b46160b9b695b4956195b065604240919451 1 9 (105113888198439) box27973_11_gram17 box27973_11_gram18
private theorem box27973_11_gram16_checked : box27973_11_gram16.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box27973_11_gram16_run box27973_11_gram16_left_eq box27973_11_gram16_right_eq box27973_11_gram17_checked box27973_11_gram18_checked

def box27973_11_gram14 : Tree 12 := .split 21 0x60b9b06560b9b06560b9b06560b9b06560b9b06560b9b0655041604360424391b0915091409194519031 5 9 (-81977355609371) box27973_11_gram15 box27973_11_gram16
private theorem box27973_11_gram14_checked : box27973_11_gram14.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box27973_11_gram14_run box27973_11_gram14_left_eq box27973_11_gram14_right_eq box27973_11_gram15_checked box27973_11_gram16_checked

def box27973_11_gram10 : Tree 12 := .split 0 0x0 1 9 (94476563813772) box27973_11_gram11 box27973_11_gram14
private theorem box27973_11_gram10_checked : box27973_11_gram10.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box27973_11_gram10_run box27973_11_gram10_left_eq box27973_11_gram10_right_eq box27973_11_gram11_checked box27973_11_gram14_checked

private def box27973_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram9_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_11_gram19_run0 : Option (Grid 12) := box27973_11_gram19_run0Rows.map Grid.ofRows
private theorem box27973_11_gram19_run0_eq : (box27973_11_gram9_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_11_gram19_run0 := by decide +kernel

private theorem box27973_11_gram19_run : box27973_11_gram9_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_11_gram19_run0 :=
  box27973_11_gram19_run0_eq

def box27973_11_gram19 : Tree 12 := .close 1 0xb695
private theorem box27973_11_gram19_checked : box27973_11_gram19.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box27973_11_gram19_run (by decide +kernel)

def box27973_11_gram9 : Tree 12 := .split 0 0x0 5 9 (-63514290901067) box27973_11_gram10 box27973_11_gram19
private theorem box27973_11_gram9_checked : box27973_11_gram9.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box27973_11_gram9_run box27973_11_gram9_left_eq box27973_11_gram9_right_eq box27973_11_gram10_checked box27973_11_gram19_checked

def box27973_11_gram7 : Tree 12 := .split 1 0xb695 1 9 (73201915044437) box27973_11_gram8 box27973_11_gram9
private theorem box27973_11_gram7_checked : box27973_11_gram7.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27973_11_gram7_run box27973_11_gram7_left_eq box27973_11_gram7_right_eq box27973_11_gram8_checked box27973_11_gram9_checked

def box27973_11_gram1 : Tree 12 := .split 0 0x0 5 9 (-100440420317675) box27973_11_gram2 box27973_11_gram7
private theorem box27973_11_gram1_checked : box27973_11_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_11_gram1_run box27973_11_gram1_left_eq box27973_11_gram1_right_eq box27973_11_gram2_checked box27973_11_gram7_checked

private theorem box27973_11_gram20_run : box27973_11_gram0_right.bind (run row27973Orientation.signs 0 0x0) = box27973_11_gram0_right :=
  run_from_zero row27973Orientation.signs 0 box27973_11_gram0_right

private def box27973_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram0_right 0 0 5 9 (-69645030011752) false).map Grid.toRows)
private def box27973_11_gram20_left : Option (Grid 12) := box27973_11_gram20_leftRows.map Grid.ofRows
private theorem box27973_11_gram20_left_eq : splitChild? row27973Orientation.signs box27973_11_gram0_right 0 0 5 9 (-69645030011752) false = box27973_11_gram20_left := by decide +kernel

private def box27973_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram0_right 0 0 5 9 (-69645030011752) true).map Grid.toRows)
private def box27973_11_gram20_right : Option (Grid 12) := box27973_11_gram20_rightRows.map Grid.ofRows
private theorem box27973_11_gram20_right_eq : splitChild? row27973Orientation.signs box27973_11_gram0_right 0 0 5 9 (-69645030011752) true = box27973_11_gram20_right := by decide +kernel

private theorem box27973_11_gram21_run : box27973_11_gram20_left.bind (run row27973Orientation.signs 0 0x0) = box27973_11_gram20_left :=
  run_from_zero row27973Orientation.signs 0 box27973_11_gram20_left

private def box27973_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram20_left 0 0 1 9 (143613317813809) false).map Grid.toRows)
private def box27973_11_gram21_left : Option (Grid 12) := box27973_11_gram21_leftRows.map Grid.ofRows
private theorem box27973_11_gram21_left_eq : splitChild? row27973Orientation.signs box27973_11_gram20_left 0 0 1 9 (143613317813809) false = box27973_11_gram21_left := by decide +kernel

private def box27973_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram20_left 0 0 1 9 (143613317813809) true).map Grid.toRows)
private def box27973_11_gram21_right : Option (Grid 12) := box27973_11_gram21_rightRows.map Grid.ofRows
private theorem box27973_11_gram21_right_eq : splitChild? row27973Orientation.signs box27973_11_gram20_left 0 0 1 9 (143613317813809) true = box27973_11_gram21_right := by decide +kernel

private def box27973_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram21_left.bind (run row27973Orientation.signs 4 0x5296924094519031))).map Grid.toRows)
private def box27973_11_gram22_run0 : Option (Grid 12) := box27973_11_gram22_run0Rows.map Grid.ofRows
private theorem box27973_11_gram22_run0_eq : (box27973_11_gram21_left.bind (run row27973Orientation.signs 4 0x5296924094519031)) = box27973_11_gram22_run0 := by decide +kernel

private theorem box27973_11_gram22_run : box27973_11_gram21_left.bind (run row27973Orientation.signs 4 0x5296924094519031) = box27973_11_gram22_run0 :=
  box27973_11_gram22_run0_eq

private def box27973_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram22_run0 0 0 5 9 (-87812370832219) false).map Grid.toRows)
private def box27973_11_gram22_left : Option (Grid 12) := box27973_11_gram22_leftRows.map Grid.ofRows
private theorem box27973_11_gram22_left_eq : splitChild? row27973Orientation.signs box27973_11_gram22_run0 0 0 5 9 (-87812370832219) false = box27973_11_gram22_left := by decide +kernel

private def box27973_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram22_run0 0 0 5 9 (-87812370832219) true).map Grid.toRows)
private def box27973_11_gram22_right : Option (Grid 12) := box27973_11_gram22_rightRows.map Grid.ofRows
private theorem box27973_11_gram22_right_eq : splitChild? row27973Orientation.signs box27973_11_gram22_run0 0 0 5 9 (-87812370832219) true = box27973_11_gram22_right := by decide +kernel

private def box27973_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram22_left.bind (run row27973Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27973_11_gram23_run0 : Option (Grid 12) := box27973_11_gram23_run0Rows.map Grid.ofRows
private theorem box27973_11_gram23_run0_eq : (box27973_11_gram22_left.bind (run row27973Orientation.signs 1 0x9051)) = box27973_11_gram23_run0 := by decide +kernel

private theorem box27973_11_gram23_run : box27973_11_gram22_left.bind (run row27973Orientation.signs 1 0x9051) = box27973_11_gram23_run0 :=
  box27973_11_gram23_run0_eq

def box27973_11_gram23 : Tree 12 := .close 1 0x9051
private theorem box27973_11_gram23_checked : box27973_11_gram23.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box27973_11_gram23_run (by decide +kernel)

private def box27973_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram22_right.bind (run row27973Orientation.signs 6 0x604264b5b461b695b4956195))).map Grid.toRows)
private def box27973_11_gram24_run0 : Option (Grid 12) := box27973_11_gram24_run0Rows.map Grid.ofRows
private theorem box27973_11_gram24_run0_eq : (box27973_11_gram22_right.bind (run row27973Orientation.signs 6 0x604264b5b461b695b4956195)) = box27973_11_gram24_run0 := by decide +kernel

private theorem box27973_11_gram24_run : box27973_11_gram22_right.bind (run row27973Orientation.signs 6 0x604264b5b461b695b4956195) = box27973_11_gram24_run0 :=
  box27973_11_gram24_run0_eq

private def box27973_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram24_run0 0 0 1 9 (129682265198458) false).map Grid.toRows)
private def box27973_11_gram24_left : Option (Grid 12) := box27973_11_gram24_leftRows.map Grid.ofRows
private theorem box27973_11_gram24_left_eq : splitChild? row27973Orientation.signs box27973_11_gram24_run0 0 0 1 9 (129682265198458) false = box27973_11_gram24_left := by decide +kernel

private def box27973_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_11_gram24_run0 0 0 1 9 (129682265198458) true).map Grid.toRows)
private def box27973_11_gram24_right : Option (Grid 12) := box27973_11_gram24_rightRows.map Grid.ofRows
private theorem box27973_11_gram24_right_eq : splitChild? row27973Orientation.signs box27973_11_gram24_run0 0 0 1 9 (129682265198458) true = box27973_11_gram24_right := by decide +kernel

private def box27973_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram24_left.bind (run row27973Orientation.signs 32 0x5096604242514051502121b0b296926521545243b0424251321060b9b296529692652154425121b09240b2965296b09592655243b061405192403240b06560434391b091509194519031))).map Grid.toRows)
private def box27973_11_gram25_run0 : Option (Grid 12) := box27973_11_gram25_run0Rows.map Grid.ofRows
private theorem box27973_11_gram25_run0_eq : (box27973_11_gram24_left.bind (run row27973Orientation.signs 32 0x5096604242514051502121b0b296926521545243b0424251321060b9b296529692652154425121b09240b2965296b09592655243b061405192403240b06560434391b091509194519031)) = box27973_11_gram25_run0 := by decide +kernel

private def box27973_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram25_run0.bind (run row27973Orientation.signs 5 0x50966042425140515021))).map Grid.toRows)
private def box27973_11_gram25_run32 : Option (Grid 12) := box27973_11_gram25_run32Rows.map Grid.ofRows
private theorem box27973_11_gram25_run32_eq : (box27973_11_gram25_run0.bind (run row27973Orientation.signs 5 0x50966042425140515021)) = box27973_11_gram25_run32 := by decide +kernel

private theorem box27973_11_gram25_run : box27973_11_gram24_left.bind (run row27973Orientation.signs 37 0x5096604242514051502121b0b296926521545243b0424251321060b9b296529692652154425121b09240b2965296b09592655243b061405192403240b06560434391b091509194519031) = box27973_11_gram25_run32 :=
  run_from_eq row27973Orientation.signs 32 5 0x5096604242514051502121b0b296926521545243b0424251321060b9b296529692652154425121b09240b2965296b09592655243b061405192403240b06560434391b091509194519031 box27973_11_gram25_run0_eq (box27973_11_gram25_run32_eq)

def box27973_11_gram25 : Tree 12 := .close 37 0x5096604242514051502121b0b296926521545243b0424251321060b9b296529692652154425121b09240b2965296b09592655243b061405192403240b06560434391b091509194519031
private theorem box27973_11_gram25_checked : box27973_11_gram25.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box27973_11_gram25_run (by decide +kernel)

private def box27973_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram24_right.bind (run row27973Orientation.signs 19 0x21b821b7b2969264b781827121902160924064b5b495b19560949264819398b1409194519031))).map Grid.toRows)
private def box27973_11_gram26_run0 : Option (Grid 12) := box27973_11_gram26_run0Rows.map Grid.ofRows
private theorem box27973_11_gram26_run0_eq : (box27973_11_gram24_right.bind (run row27973Orientation.signs 19 0x21b821b7b2969264b781827121902160924064b5b495b19560949264819398b1409194519031)) = box27973_11_gram26_run0 := by decide +kernel

private theorem box27973_11_gram26_run : box27973_11_gram24_right.bind (run row27973Orientation.signs 19 0x21b821b7b2969264b781827121902160924064b5b495b19560949264819398b1409194519031) = box27973_11_gram26_run0 :=
  box27973_11_gram26_run0_eq

def box27973_11_gram26 : Tree 12 := .close 19 0x21b821b7b2969264b781827121902160924064b5b495b19560949264819398b1409194519031
private theorem box27973_11_gram26_checked : box27973_11_gram26.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box27973_11_gram26_run (by decide +kernel)

def box27973_11_gram24 : Tree 12 := .split 6 0x604264b5b461b695b4956195 1 9 (129682265198458) box27973_11_gram25 box27973_11_gram26
private theorem box27973_11_gram24_checked : box27973_11_gram24.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box27973_11_gram24_run box27973_11_gram24_left_eq box27973_11_gram24_right_eq box27973_11_gram25_checked box27973_11_gram26_checked

def box27973_11_gram22 : Tree 12 := .split 4 0x5296924094519031 5 9 (-87812370832219) box27973_11_gram23 box27973_11_gram24
private theorem box27973_11_gram22_checked : box27973_11_gram22.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box27973_11_gram22_run box27973_11_gram22_left_eq box27973_11_gram22_right_eq box27973_11_gram23_checked box27973_11_gram24_checked

private def box27973_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram21_right.bind (run row27973Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27973_11_gram27_run0 : Option (Grid 12) := box27973_11_gram27_run0Rows.map Grid.ofRows
private theorem box27973_11_gram27_run0_eq : (box27973_11_gram21_right.bind (run row27973Orientation.signs 1 0x9051)) = box27973_11_gram27_run0 := by decide +kernel

private theorem box27973_11_gram27_run : box27973_11_gram21_right.bind (run row27973Orientation.signs 1 0x9051) = box27973_11_gram27_run0 :=
  box27973_11_gram27_run0_eq

def box27973_11_gram27 : Tree 12 := .close 1 0x9051
private theorem box27973_11_gram27_checked : box27973_11_gram27.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box27973_11_gram27_run (by decide +kernel)

def box27973_11_gram21 : Tree 12 := .split 0 0x0 1 9 (143613317813809) box27973_11_gram22 box27973_11_gram27
private theorem box27973_11_gram21_checked : box27973_11_gram21.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box27973_11_gram21_run box27973_11_gram21_left_eq box27973_11_gram21_right_eq box27973_11_gram22_checked box27973_11_gram27_checked

private def box27973_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_11_gram20_right.bind (run row27973Orientation.signs 2 0xb596b695))).map Grid.toRows)
private def box27973_11_gram28_run0 : Option (Grid 12) := box27973_11_gram28_run0Rows.map Grid.ofRows
private theorem box27973_11_gram28_run0_eq : (box27973_11_gram20_right.bind (run row27973Orientation.signs 2 0xb596b695)) = box27973_11_gram28_run0 := by decide +kernel

private theorem box27973_11_gram28_run : box27973_11_gram20_right.bind (run row27973Orientation.signs 2 0xb596b695) = box27973_11_gram28_run0 :=
  box27973_11_gram28_run0_eq

def box27973_11_gram28 : Tree 12 := .close 2 0xb596b695
private theorem box27973_11_gram28_checked : box27973_11_gram28.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box27973_11_gram28_run (by decide +kernel)

def box27973_11_gram20 : Tree 12 := .split 0 0x0 5 9 (-69645030011752) box27973_11_gram21 box27973_11_gram28
private theorem box27973_11_gram20_checked : box27973_11_gram20.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27973_11_gram20_run box27973_11_gram20_left_eq box27973_11_gram20_right_eq box27973_11_gram21_checked box27973_11_gram28_checked

def box27973_11_gram0 : Tree 12 := .split 3 0x321085ba5263 1 9 (115751212583107) box27973_11_gram1 box27973_11_gram20
private theorem box27973_11_gram0_checked : box27973_11_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_11_start = true :=
  Tree.checkToFrom_split_eq box27973_11_gram0_run box27973_11_gram0_left_eq box27973_11_gram0_right_eq box27973_11_gram1_checked box27973_11_gram20_checked

def box27973_11 : CoherenceTree 12 := .box box27973_11_gram0

theorem box27973_11_checked : box27973_11.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27973_11_gram0)
    box27973_11_start_eq box27973_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
