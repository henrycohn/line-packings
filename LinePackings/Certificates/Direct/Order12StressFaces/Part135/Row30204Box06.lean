module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30204 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30204_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30204Pattern row30204Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30204_6_start : Option (Grid 12) := box30204_6_startRows.map Grid.ofRows
private theorem box30204_6_start_eq : (some (angleStart row30204Pattern row30204Cuts (206373934487043, 206743370393976))) = box30204_6_start := by decide +kernel

private def box30204_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_start.bind (run row30204Orientation.signs 13 0xb69481b9b6a8b4a8b498a8949864a397439798a682a642a66194))).map Grid.toRows)
private def box30204_6_gram0_run0 : Option (Grid 12) := box30204_6_gram0_run0Rows.map Grid.ofRows
private theorem box30204_6_gram0_run0_eq : (box30204_6_start.bind (run row30204Orientation.signs 13 0xb69481b9b6a8b4a8b498a8949864a397439798a682a642a66194)) = box30204_6_gram0_run0 := by decide +kernel

private theorem box30204_6_gram0_run : box30204_6_start.bind (run row30204Orientation.signs 13 0xb69481b9b6a8b4a8b498a8949864a397439798a682a642a66194) = box30204_6_gram0_run0 :=
  box30204_6_gram0_run0_eq

private def box30204_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_6_gram0_run0 0 0 3 4 (81375407942205) false).map Grid.toRows)
private def box30204_6_gram0_left : Option (Grid 12) := box30204_6_gram0_leftRows.map Grid.ofRows
private theorem box30204_6_gram0_left_eq : splitChild? row30204Orientation.signs box30204_6_gram0_run0 0 0 3 4 (81375407942205) false = box30204_6_gram0_left := by decide +kernel

private def box30204_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_6_gram0_run0 0 0 3 4 (81375407942205) true).map Grid.toRows)
private def box30204_6_gram0_right : Option (Grid 12) := box30204_6_gram0_rightRows.map Grid.ofRows
private theorem box30204_6_gram0_right_eq : splitChild? row30204Orientation.signs box30204_6_gram0_run0 0 0 3 4 (81375407942205) true = box30204_6_gram0_right := by decide +kernel

private def box30204_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram0_left.bind (run row30204Orientation.signs 7 0x60727693215332a793a6a364a394))).map Grid.toRows)
private def box30204_6_gram1_run0 : Option (Grid 12) := box30204_6_gram1_run0Rows.map Grid.ofRows
private theorem box30204_6_gram1_run0_eq : (box30204_6_gram0_left.bind (run row30204Orientation.signs 7 0x60727693215332a793a6a364a394)) = box30204_6_gram1_run0 := by decide +kernel

private theorem box30204_6_gram1_run : box30204_6_gram0_left.bind (run row30204Orientation.signs 7 0x60727693215332a793a6a364a394) = box30204_6_gram1_run0 :=
  box30204_6_gram1_run0_eq

private def box30204_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_6_gram1_run0 0 0 3 4 (51261004707492) false).map Grid.toRows)
private def box30204_6_gram1_left : Option (Grid 12) := box30204_6_gram1_leftRows.map Grid.ofRows
private theorem box30204_6_gram1_left_eq : splitChild? row30204Orientation.signs box30204_6_gram1_run0 0 0 3 4 (51261004707492) false = box30204_6_gram1_left := by decide +kernel

private def box30204_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_6_gram1_run0 0 0 3 4 (51261004707492) true).map Grid.toRows)
private def box30204_6_gram1_right : Option (Grid 12) := box30204_6_gram1_rightRows.map Grid.ofRows
private theorem box30204_6_gram1_right_eq : splitChild? row30204Orientation.signs box30204_6_gram1_run0 0 0 3 4 (51261004707492) true = box30204_6_gram1_right := by decide +kernel

private def box30204_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram1_left.bind (run row30204Orientation.signs 32 0x746565747654749354739743764374a2438265425342543142318230312032a7a29653749264326442632163614374a2547142316120312032a7a296926432647193914321436043534260329231423140313120326421433120421032644063214360b1403161303120421021bab2a83264a1644063614360b14031823042306130312021bab0a8a164b083607361438043a0724072403142303120b2a874a676a376937493a0834263a0632153b391403182303120b3a832a793a6a3648043))).map Grid.toRows)
private def box30204_6_gram2_run0 : Option (Grid 12) := box30204_6_gram2_run0Rows.map Grid.ofRows
private theorem box30204_6_gram2_run0_eq : (box30204_6_gram1_left.bind (run row30204Orientation.signs 32 0x746565747654749354739743764374a2438265425342543142318230312032a7a29653749264326442632163614374a2547142316120312032a7a296926432647193914321436043534260329231423140313120326421433120421032644063214360b1403161303120421021bab2a83264a1644063614360b14031823042306130312021bab0a8a164b083607361438043a0724072403142303120b2a874a676a376937493a0834263a0632153b391403182303120b3a832a793a6a3648043)) = box30204_6_gram2_run0 := by decide +kernel

private def box30204_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram2_run0.bind (run row30204Orientation.signs 32 0x746565747654749354739743764374a2438265425342543142318230312032a7a29653749264326442632163614374a2547142316120312032a7a296926432647193914321436043534260329231423140313120326421433120421032644063214360b1403161303120421021bab2a83264a1644063614360b1403182304230))).map Grid.toRows)
private def box30204_6_gram2_run32 : Option (Grid 12) := box30204_6_gram2_run32Rows.map Grid.ofRows
private theorem box30204_6_gram2_run32_eq : (box30204_6_gram2_run0.bind (run row30204Orientation.signs 32 0x746565747654749354739743764374a2438265425342543142318230312032a7a29653749264326442632163614374a2547142316120312032a7a296926432647193914321436043534260329231423140313120326421433120421032644063214360b1403161303120421021bab2a83264a1644063614360b1403182304230)) = box30204_6_gram2_run32 := by decide +kernel

private def box30204_6_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram2_run32.bind (run row30204Orientation.signs 32 0x746565747654749354739743764374a2438265425342543142318230312032a7a29653749264326442632163614374a2547142316120312032a7a29692643264))).map Grid.toRows)
private def box30204_6_gram2_run64 : Option (Grid 12) := box30204_6_gram2_run64Rows.map Grid.ofRows
private theorem box30204_6_gram2_run64_eq : (box30204_6_gram2_run32.bind (run row30204Orientation.signs 32 0x746565747654749354739743764374a2438265425342543142318230312032a7a29653749264326442632163614374a2547142316120312032a7a29692643264)) = box30204_6_gram2_run64 := by decide +kernel

private theorem box30204_6_gram2_run : box30204_6_gram1_left.bind (run row30204Orientation.signs 96 0x746565747654749354739743764374a2438265425342543142318230312032a7a29653749264326442632163614374a2547142316120312032a7a296926432647193914321436043534260329231423140313120326421433120421032644063214360b1403161303120421021bab2a83264a1644063614360b14031823042306130312021bab0a8a164b083607361438043a0724072403142303120b2a874a676a376937493a0834263a0632153b391403182303120b3a832a793a6a3648043) = box30204_6_gram2_run64 :=
  run_from_eq row30204Orientation.signs 32 64 0x746565747654749354739743764374a2438265425342543142318230312032a7a29653749264326442632163614374a2547142316120312032a7a296926432647193914321436043534260329231423140313120326421433120421032644063214360b1403161303120421021bab2a83264a1644063614360b14031823042306130312021bab0a8a164b083607361438043a0724072403142303120b2a874a676a376937493a0834263a0632153b391403182303120b3a832a793a6a3648043 box30204_6_gram2_run0_eq (run_from_eq row30204Orientation.signs 32 32 0x746565747654749354739743764374a2438265425342543142318230312032a7a29653749264326442632163614374a2547142316120312032a7a296926432647193914321436043534260329231423140313120326421433120421032644063214360b1403161303120421021bab2a83264a1644063614360b1403182304230 box30204_6_gram2_run32_eq (box30204_6_gram2_run64_eq))

def box30204_6_gram2 : Tree 12 := .close 96 0x746565747654749354739743764374a2438265425342543142318230312032a7a29653749264326442632163614374a2547142316120312032a7a296926432647193914321436043534260329231423140313120326421433120421032644063214360b1403161303120421021bab2a83264a1644063614360b14031823042306130312021bab0a8a164b083607361438043a0724072403142303120b2a874a676a376937493a0834263a0632153b391403182303120b3a832a793a6a3648043
private theorem box30204_6_gram2_checked : box30204_6_gram2.checkToFrom row30204Orientation.signs (fun _ => false) box30204_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box30204_6_gram2_run (by decide +kernel)

private def box30204_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram1_right.bind (run row30204Orientation.signs 11 0xa0726072407274a676a376937493426332a793a6a364))).map Grid.toRows)
private def box30204_6_gram3_run0 : Option (Grid 12) := box30204_6_gram3_run0Rows.map Grid.ofRows
private theorem box30204_6_gram3_run0_eq : (box30204_6_gram1_right.bind (run row30204Orientation.signs 11 0xa0726072407274a676a376937493426332a793a6a364)) = box30204_6_gram3_run0 := by decide +kernel

private theorem box30204_6_gram3_run : box30204_6_gram1_right.bind (run row30204Orientation.signs 11 0xa0726072407274a676a376937493426332a793a6a364) = box30204_6_gram3_run0 :=
  box30204_6_gram3_run0_eq

private def box30204_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_6_gram3_run0 0 0 3 4 (66318206324848) false).map Grid.toRows)
private def box30204_6_gram3_left : Option (Grid 12) := box30204_6_gram3_leftRows.map Grid.ofRows
private theorem box30204_6_gram3_left_eq : splitChild? row30204Orientation.signs box30204_6_gram3_run0 0 0 3 4 (66318206324848) false = box30204_6_gram3_left := by decide +kernel

private def box30204_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_6_gram3_run0 0 0 3 4 (66318206324848) true).map Grid.toRows)
private def box30204_6_gram3_right : Option (Grid 12) := box30204_6_gram3_rightRows.map Grid.ofRows
private theorem box30204_6_gram3_right_eq : splitChild? row30204Orientation.signs box30204_6_gram3_run0 0 0 3 4 (66318206324848) true = box30204_6_gram3_right := by decide +kernel

private def box30204_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram3_left.bind (run row30204Orientation.signs 32 0xb175b1a4a1647193b783b483b3916130312032a7218672b5b17591846184318481647193b7a03190612082ba81b9b2a8b0a821869184618490847093a06390436043b0a28041403182a0319082ba81b991849084a0639063406381438043604360b14031312081b9b2a8b0a89184a0634063814361432143a0b160b182303120421081b9b0a8a164a193914361432143804340313120421021bab2a8b3a68794a164a0634063614360724072403182303120b6a8219797a674a6ba9476a380a3769374937193b083a0834263a063b49832a793a6a894b3949864a36486438043))).map Grid.toRows)
private def box30204_6_gram4_run0 : Option (Grid 12) := box30204_6_gram4_run0Rows.map Grid.ofRows
private theorem box30204_6_gram4_run0_eq : (box30204_6_gram3_left.bind (run row30204Orientation.signs 32 0xb175b1a4a1647193b783b483b3916130312032a7218672b5b17591846184318481647193b7a03190612082ba81b9b2a8b0a821869184618490847093a06390436043b0a28041403182a0319082ba81b991849084a0639063406381438043604360b14031312081b9b2a8b0a89184a0634063814361432143a0b160b182303120421081b9b0a8a164a193914361432143804340313120421021bab2a8b3a68794a164a0634063614360724072403182303120b6a8219797a674a6ba9476a380a3769374937193b083a0834263a063b49832a793a6a894b3949864a36486438043)) = box30204_6_gram4_run0 := by decide +kernel

private def box30204_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram4_run0.bind (run row30204Orientation.signs 32 0xb175b1a4a1647193b783b483b3916130312032a7218672b5b17591846184318481647193b7a03190612082ba81b9b2a8b0a821869184618490847093a06390436043b0a28041403182a0319082ba81b991849084a0639063406381438043604360b14031312081b9b2a8b0a89184a0634063814361432143a0b160b182303120421081b9b0a8a164a193914361432143804340313120421021bab2a8b3a68794))).map Grid.toRows)
private def box30204_6_gram4_run32 : Option (Grid 12) := box30204_6_gram4_run32Rows.map Grid.ofRows
private theorem box30204_6_gram4_run32_eq : (box30204_6_gram4_run0.bind (run row30204Orientation.signs 32 0xb175b1a4a1647193b783b483b3916130312032a7218672b5b17591846184318481647193b7a03190612082ba81b9b2a8b0a821869184618490847093a06390436043b0a28041403182a0319082ba81b991849084a0639063406381438043604360b14031312081b9b2a8b0a89184a0634063814361432143a0b160b182303120421081b9b0a8a164a193914361432143804340313120421021bab2a8b3a68794)) = box30204_6_gram4_run32 := by decide +kernel

private def box30204_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram4_run32.bind (run row30204Orientation.signs 32 0xb175b1a4a1647193b783b483b3916130312032a7218672b5b17591846184318481647193b7a03190612082ba81b9b2a8b0a821869184618490847093a06390436043b0a28041403182a0319082ba81b991849084a06390634063814380436043))).map Grid.toRows)
private def box30204_6_gram4_run64 : Option (Grid 12) := box30204_6_gram4_run64Rows.map Grid.ofRows
private theorem box30204_6_gram4_run64_eq : (box30204_6_gram4_run32.bind (run row30204Orientation.signs 32 0xb175b1a4a1647193b783b483b3916130312032a7218672b5b17591846184318481647193b7a03190612082ba81b9b2a8b0a821869184618490847093a06390436043b0a28041403182a0319082ba81b991849084a06390634063814380436043)) = box30204_6_gram4_run64 := by decide +kernel

private def box30204_6_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram4_run64.bind (run row30204Orientation.signs 16 0xb175b1a4a1647193b783b483b3916130312032a7218672b5b175918461843184))).map Grid.toRows)
private def box30204_6_gram4_run96 : Option (Grid 12) := box30204_6_gram4_run96Rows.map Grid.ofRows
private theorem box30204_6_gram4_run96_eq : (box30204_6_gram4_run64.bind (run row30204Orientation.signs 16 0xb175b1a4a1647193b783b483b3916130312032a7218672b5b175918461843184)) = box30204_6_gram4_run96 := by decide +kernel

private theorem box30204_6_gram4_run : box30204_6_gram3_left.bind (run row30204Orientation.signs 112 0xb175b1a4a1647193b783b483b3916130312032a7218672b5b17591846184318481647193b7a03190612082ba81b9b2a8b0a821869184618490847093a06390436043b0a28041403182a0319082ba81b991849084a0639063406381438043604360b14031312081b9b2a8b0a89184a0634063814361432143a0b160b182303120421081b9b0a8a164a193914361432143804340313120421021bab2a8b3a68794a164a0634063614360724072403182303120b6a8219797a674a6ba9476a380a3769374937193b083a0834263a063b49832a793a6a894b3949864a36486438043) = box30204_6_gram4_run96 :=
  run_from_eq row30204Orientation.signs 32 80 0xb175b1a4a1647193b783b483b3916130312032a7218672b5b17591846184318481647193b7a03190612082ba81b9b2a8b0a821869184618490847093a06390436043b0a28041403182a0319082ba81b991849084a0639063406381438043604360b14031312081b9b2a8b0a89184a0634063814361432143a0b160b182303120421081b9b0a8a164a193914361432143804340313120421021bab2a8b3a68794a164a0634063614360724072403182303120b6a8219797a674a6ba9476a380a3769374937193b083a0834263a063b49832a793a6a894b3949864a36486438043 box30204_6_gram4_run0_eq (run_from_eq row30204Orientation.signs 32 48 0xb175b1a4a1647193b783b483b3916130312032a7218672b5b17591846184318481647193b7a03190612082ba81b9b2a8b0a821869184618490847093a06390436043b0a28041403182a0319082ba81b991849084a0639063406381438043604360b14031312081b9b2a8b0a89184a0634063814361432143a0b160b182303120421081b9b0a8a164a193914361432143804340313120421021bab2a8b3a68794 box30204_6_gram4_run32_eq (run_from_eq row30204Orientation.signs 32 16 0xb175b1a4a1647193b783b483b3916130312032a7218672b5b17591846184318481647193b7a03190612082ba81b9b2a8b0a821869184618490847093a06390436043b0a28041403182a0319082ba81b991849084a06390634063814380436043 box30204_6_gram4_run64_eq (box30204_6_gram4_run96_eq)))

def box30204_6_gram4 : Tree 12 := .close 112 0xb175b1a4a1647193b783b483b3916130312032a7218672b5b17591846184318481647193b7a03190612082ba81b9b2a8b0a821869184618490847093a06390436043b0a28041403182a0319082ba81b991849084a0639063406381438043604360b14031312081b9b2a8b0a89184a0634063814361432143a0b160b182303120421081b9b0a8a164a193914361432143804340313120421021bab2a8b3a68794a164a0634063614360724072403182303120b6a8219797a674a6ba9476a380a3769374937193b083a0834263a063b49832a793a6a894b3949864a36486438043
private theorem box30204_6_gram4_checked : box30204_6_gram4.checkToFrom row30204Orientation.signs (fun _ => false) box30204_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box30204_6_gram4_run (by decide +kernel)

private def box30204_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram3_right.bind (run row30204Orientation.signs 32 0x319771b5b1a49184a1648164b7937193b783b483b3916130312060ba81b9b0a8218691a461a43264a1648164a193a0638043b0a280a2b062a0b160b140318230613021303120321082ba21ba81b9b2a8b0a84286a1b431b4a18491843264a164816480a3a06381436072b06282306130312082ba21ba81b9b6a8b3a8b2a897a6428661b431b4ba94b694a16487a376a380a3b083a063823082ba61b9b6a8b4a8b3a8b2a8ba98b49832a787a693a6a894b3949864a3643264826386438043))).map Grid.toRows)
private def box30204_6_gram5_run0 : Option (Grid 12) := box30204_6_gram5_run0Rows.map Grid.ofRows
private theorem box30204_6_gram5_run0_eq : (box30204_6_gram3_right.bind (run row30204Orientation.signs 32 0x319771b5b1a49184a1648164b7937193b783b483b3916130312060ba81b9b0a8218691a461a43264a1648164a193a0638043b0a280a2b062a0b160b140318230613021303120321082ba21ba81b9b2a8b0a84286a1b431b4a18491843264a164816480a3a06381436072b06282306130312082ba21ba81b9b6a8b3a8b2a897a6428661b431b4ba94b694a16487a376a380a3b083a063823082ba61b9b6a8b4a8b3a8b2a8ba98b49832a787a693a6a894b3949864a3643264826386438043)) = box30204_6_gram5_run0 := by decide +kernel

private def box30204_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram5_run0.bind (run row30204Orientation.signs 32 0x319771b5b1a49184a1648164b7937193b783b483b3916130312060ba81b9b0a8218691a461a43264a1648164a193a0638043b0a280a2b062a0b160b140318230613021303120321082ba21ba81b9b2a8b0a84286a1b431b4a18491843264a164816480a3a06381436072b06282306130312082ba21ba81b9b6a8b3a8b2a8))).map Grid.toRows)
private def box30204_6_gram5_run32 : Option (Grid 12) := box30204_6_gram5_run32Rows.map Grid.ofRows
private theorem box30204_6_gram5_run32_eq : (box30204_6_gram5_run0.bind (run row30204Orientation.signs 32 0x319771b5b1a49184a1648164b7937193b783b483b3916130312060ba81b9b0a8218691a461a43264a1648164a193a0638043b0a280a2b062a0b160b140318230613021303120321082ba21ba81b9b2a8b0a84286a1b431b4a18491843264a164816480a3a06381436072b06282306130312082ba21ba81b9b6a8b3a8b2a8)) = box30204_6_gram5_run32 := by decide +kernel

private def box30204_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram5_run32.bind (run row30204Orientation.signs 31 0x319771b5b1a49184a1648164b7937193b783b483b3916130312060ba81b9b0a8218691a461a43264a1648164a193a0638043b0a280a2b062a0b160b14031))).map Grid.toRows)
private def box30204_6_gram5_run64 : Option (Grid 12) := box30204_6_gram5_run64Rows.map Grid.ofRows
private theorem box30204_6_gram5_run64_eq : (box30204_6_gram5_run32.bind (run row30204Orientation.signs 31 0x319771b5b1a49184a1648164b7937193b783b483b3916130312060ba81b9b0a8218691a461a43264a1648164a193a0638043b0a280a2b062a0b160b14031)) = box30204_6_gram5_run64 := by decide +kernel

private theorem box30204_6_gram5_run : box30204_6_gram3_right.bind (run row30204Orientation.signs 95 0x319771b5b1a49184a1648164b7937193b783b483b3916130312060ba81b9b0a8218691a461a43264a1648164a193a0638043b0a280a2b062a0b160b140318230613021303120321082ba21ba81b9b2a8b0a84286a1b431b4a18491843264a164816480a3a06381436072b06282306130312082ba21ba81b9b6a8b3a8b2a897a6428661b431b4ba94b694a16487a376a380a3b083a063823082ba61b9b6a8b4a8b3a8b2a8ba98b49832a787a693a6a894b3949864a3643264826386438043) = box30204_6_gram5_run64 :=
  run_from_eq row30204Orientation.signs 32 63 0x319771b5b1a49184a1648164b7937193b783b483b3916130312060ba81b9b0a8218691a461a43264a1648164a193a0638043b0a280a2b062a0b160b140318230613021303120321082ba21ba81b9b2a8b0a84286a1b431b4a18491843264a164816480a3a06381436072b06282306130312082ba21ba81b9b6a8b3a8b2a897a6428661b431b4ba94b694a16487a376a380a3b083a063823082ba61b9b6a8b4a8b3a8b2a8ba98b49832a787a693a6a894b3949864a3643264826386438043 box30204_6_gram5_run0_eq (run_from_eq row30204Orientation.signs 32 31 0x319771b5b1a49184a1648164b7937193b783b483b3916130312060ba81b9b0a8218691a461a43264a1648164a193a0638043b0a280a2b062a0b160b140318230613021303120321082ba21ba81b9b2a8b0a84286a1b431b4a18491843264a164816480a3a06381436072b06282306130312082ba21ba81b9b6a8b3a8b2a8 box30204_6_gram5_run32_eq (box30204_6_gram5_run64_eq))

def box30204_6_gram5 : Tree 12 := .close 95 0x319771b5b1a49184a1648164b7937193b783b483b3916130312060ba81b9b0a8218691a461a43264a1648164a193a0638043b0a280a2b062a0b160b140318230613021303120321082ba21ba81b9b2a8b0a84286a1b431b4a18491843264a164816480a3a06381436072b06282306130312082ba21ba81b9b6a8b3a8b2a897a6428661b431b4ba94b694a16487a376a380a3b083a063823082ba61b9b6a8b4a8b3a8b2a8ba98b49832a787a693a6a894b3949864a3643264826386438043
private theorem box30204_6_gram5_checked : box30204_6_gram5.checkToFrom row30204Orientation.signs (fun _ => false) box30204_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box30204_6_gram5_run (by decide +kernel)

def box30204_6_gram3 : Tree 12 := .split 11 0xa0726072407274a676a376937493426332a793a6a364 3 4 (66318206324848) box30204_6_gram4 box30204_6_gram5
private theorem box30204_6_gram3_checked : box30204_6_gram3.checkToFrom row30204Orientation.signs (fun _ => false) box30204_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30204_6_gram3_run box30204_6_gram3_left_eq box30204_6_gram3_right_eq box30204_6_gram4_checked box30204_6_gram5_checked

def box30204_6_gram1 : Tree 12 := .split 7 0x60727693215332a793a6a364a394 3 4 (51261004707492) box30204_6_gram2 box30204_6_gram3
private theorem box30204_6_gram1_checked : box30204_6_gram1.checkToFrom row30204Orientation.signs (fun _ => false) box30204_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30204_6_gram1_run box30204_6_gram1_left_eq box30204_6_gram1_right_eq box30204_6_gram2_checked box30204_6_gram3_checked

private def box30204_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram0_right.bind (run row30204Orientation.signs 2 0xb3845364))).map Grid.toRows)
private def box30204_6_gram6_run0 : Option (Grid 12) := box30204_6_gram6_run0Rows.map Grid.ofRows
private theorem box30204_6_gram6_run0_eq : (box30204_6_gram0_right.bind (run row30204Orientation.signs 2 0xb3845364)) = box30204_6_gram6_run0 := by decide +kernel

private theorem box30204_6_gram6_run : box30204_6_gram0_right.bind (run row30204Orientation.signs 2 0xb3845364) = box30204_6_gram6_run0 :=
  box30204_6_gram6_run0_eq

private def box30204_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_6_gram6_run0 0 0 3 4 (111489811176918) false).map Grid.toRows)
private def box30204_6_gram6_left : Option (Grid 12) := box30204_6_gram6_leftRows.map Grid.ofRows
private theorem box30204_6_gram6_left_eq : splitChild? row30204Orientation.signs box30204_6_gram6_run0 0 0 3 4 (111489811176918) false = box30204_6_gram6_left := by decide +kernel

private def box30204_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_6_gram6_run0 0 0 3 4 (111489811176918) true).map Grid.toRows)
private def box30204_6_gram6_right : Option (Grid 12) := box30204_6_gram6_rightRows.map Grid.ofRows
private theorem box30204_6_gram6_right_eq : splitChild? row30204Orientation.signs box30204_6_gram6_run0 0 0 3 4 (111489811176918) true = box30204_6_gram6_right := by decide +kernel

private def box30204_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram6_left.bind (run row30204Orientation.signs 27 0x2197719595b3539795b3539795b3607240725397318495b376a374937193426382ba81b9b3a832a793a6a8949864a364326486439543))).map Grid.toRows)
private def box30204_6_gram7_run0 : Option (Grid 12) := box30204_6_gram7_run0Rows.map Grid.ofRows
private theorem box30204_6_gram7_run0_eq : (box30204_6_gram6_left.bind (run row30204Orientation.signs 27 0x2197719595b3539795b3539795b3607240725397318495b376a374937193426382ba81b9b3a832a793a6a8949864a364326486439543)) = box30204_6_gram7_run0 := by decide +kernel

private theorem box30204_6_gram7_run : box30204_6_gram6_left.bind (run row30204Orientation.signs 27 0x2197719595b3539795b3539795b3607240725397318495b376a374937193426382ba81b9b3a832a793a6a8949864a364326486439543) = box30204_6_gram7_run0 :=
  box30204_6_gram7_run0_eq

private def box30204_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_6_gram7_run0 0 0 3 4 (96432609559561) false).map Grid.toRows)
private def box30204_6_gram7_left : Option (Grid 12) := box30204_6_gram7_leftRows.map Grid.ofRows
private theorem box30204_6_gram7_left_eq : splitChild? row30204Orientation.signs box30204_6_gram7_run0 0 0 3 4 (96432609559561) false = box30204_6_gram7_left := by decide +kernel

private def box30204_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_6_gram7_run0 0 0 3 4 (96432609559561) true).map Grid.toRows)
private def box30204_6_gram7_right : Option (Grid 12) := box30204_6_gram7_rightRows.map Grid.ofRows
private theorem box30204_6_gram7_right_eq : splitChild? row30204Orientation.signs box30204_6_gram7_run0 0 0 3 4 (96432609559561) true = box30204_6_gram7_right := by decide +kernel

private def box30204_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram7_left.bind (run row30204Orientation.signs 30 0x3210218661b431b4b6943264816482a3823061302130312082ba31b9b6a8b4a8b3a8ba98b49893a64286a8949864a364326482638643214380433120))).map Grid.toRows)
private def box30204_6_gram8_run0 : Option (Grid 12) := box30204_6_gram8_run0Rows.map Grid.ofRows
private theorem box30204_6_gram8_run0_eq : (box30204_6_gram7_left.bind (run row30204Orientation.signs 30 0x3210218661b431b4b6943264816482a3823061302130312082ba31b9b6a8b4a8b3a8ba98b49893a64286a8949864a364326482638643214380433120)) = box30204_6_gram8_run0 := by decide +kernel

private theorem box30204_6_gram8_run : box30204_6_gram7_left.bind (run row30204Orientation.signs 30 0x3210218661b431b4b6943264816482a3823061302130312082ba31b9b6a8b4a8b3a8ba98b49893a64286a8949864a364326482638643214380433120) = box30204_6_gram8_run0 :=
  box30204_6_gram8_run0_eq

def box30204_6_gram8 : Tree 12 := .close 30 0x3210218661b431b4b6943264816482a3823061302130312082ba31b9b6a8b4a8b3a8ba98b49893a64286a8949864a364326482638643214380433120
private theorem box30204_6_gram8_checked : box30204_6_gram8.checkToFrom row30204Orientation.signs (fun _ => false) box30204_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box30204_6_gram8_run (by decide +kernel)

private def box30204_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram7_right.bind (run row30204Orientation.signs 23 0x4261423161302130312061b931b9b6a8b3a8ba9842862186a894918461849864a364936432648263864381433120))).map Grid.toRows)
private def box30204_6_gram9_run0 : Option (Grid 12) := box30204_6_gram9_run0Rows.map Grid.ofRows
private theorem box30204_6_gram9_run0_eq : (box30204_6_gram7_right.bind (run row30204Orientation.signs 23 0x4261423161302130312061b931b9b6a8b3a8ba9842862186a894918461849864a364936432648263864381433120)) = box30204_6_gram9_run0 := by decide +kernel

private theorem box30204_6_gram9_run : box30204_6_gram7_right.bind (run row30204Orientation.signs 23 0x4261423161302130312061b931b9b6a8b3a8ba9842862186a894918461849864a364936432648263864381433120) = box30204_6_gram9_run0 :=
  box30204_6_gram9_run0_eq

def box30204_6_gram9 : Tree 12 := .close 23 0x4261423161302130312061b931b9b6a8b3a8ba9842862186a894918461849864a364936432648263864381433120
private theorem box30204_6_gram9_checked : box30204_6_gram9.checkToFrom row30204Orientation.signs (fun _ => false) box30204_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box30204_6_gram9_run (by decide +kernel)

def box30204_6_gram7 : Tree 12 := .split 27 0x2197719595b3539795b3539795b3607240725397318495b376a374937193426382ba81b9b3a832a793a6a8949864a364326486439543 3 4 (96432609559561) box30204_6_gram8 box30204_6_gram9
private theorem box30204_6_gram7_checked : box30204_6_gram7.checkToFrom row30204Orientation.signs (fun _ => false) box30204_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box30204_6_gram7_run box30204_6_gram7_left_eq box30204_6_gram7_right_eq box30204_6_gram8_checked box30204_6_gram9_checked

private def box30204_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_6_gram6_right.bind (run row30204Orientation.signs 8 0x61526542614242512130318432645463))).map Grid.toRows)
private def box30204_6_gram10_run0 : Option (Grid 12) := box30204_6_gram10_run0Rows.map Grid.ofRows
private theorem box30204_6_gram10_run0_eq : (box30204_6_gram6_right.bind (run row30204Orientation.signs 8 0x61526542614242512130318432645463)) = box30204_6_gram10_run0 := by decide +kernel

private theorem box30204_6_gram10_run : box30204_6_gram6_right.bind (run row30204Orientation.signs 8 0x61526542614242512130318432645463) = box30204_6_gram10_run0 :=
  box30204_6_gram10_run0_eq

def box30204_6_gram10 : Tree 12 := .close 8 0x61526542614242512130318432645463
private theorem box30204_6_gram10_checked : box30204_6_gram10.checkToFrom row30204Orientation.signs (fun _ => false) box30204_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box30204_6_gram10_run (by decide +kernel)

def box30204_6_gram6 : Tree 12 := .split 2 0xb3845364 3 4 (111489811176918) box30204_6_gram7 box30204_6_gram10
private theorem box30204_6_gram6_checked : box30204_6_gram6.checkToFrom row30204Orientation.signs (fun _ => false) box30204_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30204_6_gram6_run box30204_6_gram6_left_eq box30204_6_gram6_right_eq box30204_6_gram7_checked box30204_6_gram10_checked

def box30204_6_gram0 : Tree 12 := .split 13 0xb69481b9b6a8b4a8b498a8949864a397439798a682a642a66194 3 4 (81375407942205) box30204_6_gram1 box30204_6_gram6
private theorem box30204_6_gram0_checked : box30204_6_gram0.checkToFrom row30204Orientation.signs (fun _ => false) box30204_6_start = true :=
  Tree.checkToFrom_split_eq box30204_6_gram0_run box30204_6_gram0_left_eq box30204_6_gram0_right_eq box30204_6_gram1_checked box30204_6_gram6_checked

def box30204_6 : CoherenceTree 12 := .box box30204_6_gram0

theorem box30204_6_checked : box30204_6.withAngles row30204Pattern row30204Orientation.signs row30204Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30204Pattern) (s := row30204Orientation.signs) (cuts := row30204Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30204_6_gram0)
    box30204_6_start_eq box30204_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
