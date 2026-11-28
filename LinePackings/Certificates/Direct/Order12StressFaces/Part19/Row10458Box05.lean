module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10458_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box10458_5_start : Option (Grid 12) := box10458_5_startRows.map Grid.ofRows
private theorem box10458_5_start_eq : (some (angleStart row10458Pattern row10458Cuts (206373934487043, 206743370393976))) = box10458_5_start := by decide +kernel

private def box10458_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_start.bind (run row10458Orientation.signs 7 0x4271213086ba4297429692763270))).map Grid.toRows)
private def box10458_5_gram0_run0 : Option (Grid 12) := box10458_5_gram0_run0Rows.map Grid.ofRows
private theorem box10458_5_gram0_run0_eq : (box10458_5_start.bind (run row10458Orientation.signs 7 0x4271213086ba4297429692763270)) = box10458_5_gram0_run0 := by decide +kernel

private theorem box10458_5_gram0_run : box10458_5_start.bind (run row10458Orientation.signs 7 0x4271213086ba4297429692763270) = box10458_5_gram0_run0 :=
  box10458_5_gram0_run0_eq

private def box10458_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram0_run0 0 0 3 9 (-118744426852853) false).map Grid.toRows)
private def box10458_5_gram0_left : Option (Grid 12) := box10458_5_gram0_leftRows.map Grid.ofRows
private theorem box10458_5_gram0_left_eq : splitChild? row10458Orientation.signs box10458_5_gram0_run0 0 0 3 9 (-118744426852853) false = box10458_5_gram0_left := by decide +kernel

private def box10458_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram0_run0 0 0 3 9 (-118744426852853) true).map Grid.toRows)
private def box10458_5_gram0_right : Option (Grid 12) := box10458_5_gram0_rightRows.map Grid.ofRows
private theorem box10458_5_gram0_right_eq : splitChild? row10458Orientation.signs box10458_5_gram0_run0 0 0 3 9 (-118744426852853) true = box10458_5_gram0_right := by decide +kernel

private def box10458_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram0_left.bind (run row10458Orientation.signs 8 0x43804031438040314380403190834391))).map Grid.toRows)
private def box10458_5_gram1_run0 : Option (Grid 12) := box10458_5_gram1_run0Rows.map Grid.ofRows
private theorem box10458_5_gram1_run0_eq : (box10458_5_gram0_left.bind (run row10458Orientation.signs 8 0x43804031438040314380403190834391)) = box10458_5_gram1_run0 := by decide +kernel

private theorem box10458_5_gram1_run : box10458_5_gram0_left.bind (run row10458Orientation.signs 8 0x43804031438040314380403190834391) = box10458_5_gram1_run0 :=
  box10458_5_gram1_run0_eq

private def box10458_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram1_run0 0 0 3 9 (-162743898623415) false).map Grid.toRows)
private def box10458_5_gram1_left : Option (Grid 12) := box10458_5_gram1_leftRows.map Grid.ofRows
private theorem box10458_5_gram1_left_eq : splitChild? row10458Orientation.signs box10458_5_gram1_run0 0 0 3 9 (-162743898623415) false = box10458_5_gram1_left := by decide +kernel

private def box10458_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram1_run0 0 0 3 9 (-162743898623415) true).map Grid.toRows)
private def box10458_5_gram1_right : Option (Grid 12) := box10458_5_gram1_rightRows.map Grid.ofRows
private theorem box10458_5_gram1_right_eq : splitChild? row10458Orientation.signs box10458_5_gram1_run0 0 0 3 9 (-162743898623415) true = box10458_5_gram1_right := by decide +kernel

private def box10458_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram1_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_5_gram2_run0 : Option (Grid 12) := box10458_5_gram2_run0Rows.map Grid.ofRows
private theorem box10458_5_gram2_run0_eq : (box10458_5_gram1_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_5_gram2_run0 := by decide +kernel

private theorem box10458_5_gram2_run : box10458_5_gram1_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_5_gram2_run0 :=
  box10458_5_gram2_run0_eq

def box10458_5_gram2 : Tree 12 := .close 1 0x9043
private theorem box10458_5_gram2_checked : box10458_5_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_5_gram2_run (by decide +kernel)

private theorem box10458_5_gram3_run : box10458_5_gram1_right.bind (run row10458Orientation.signs 0 0x0) = box10458_5_gram1_right :=
  run_from_zero row10458Orientation.signs 0 box10458_5_gram1_right

private def box10458_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram1_right 0 0 3 4 (87655359715458) false).map Grid.toRows)
private def box10458_5_gram3_left : Option (Grid 12) := box10458_5_gram3_leftRows.map Grid.ofRows
private theorem box10458_5_gram3_left_eq : splitChild? row10458Orientation.signs box10458_5_gram1_right 0 0 3 4 (87655359715458) false = box10458_5_gram3_left := by decide +kernel

private def box10458_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram1_right 0 0 3 4 (87655359715458) true).map Grid.toRows)
private def box10458_5_gram3_right : Option (Grid 12) := box10458_5_gram3_rightRows.map Grid.ofRows
private theorem box10458_5_gram3_right_eq : splitChild? row10458Orientation.signs box10458_5_gram1_right 0 0 3 4 (87655359715458) true = box10458_5_gram3_right := by decide +kernel

private def box10458_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram3_left.bind (run row10458Orientation.signs 32 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240642087a9b3a8a398a397829642969286a2949271a74140314380427087406420a1978296429692867183927140314380642087a982964296928671839271a74140314380427021708740642087a9a19782964296928671839873804370439271a7414031438042702170874087a960a8a19782b6a094b254b4a37183a741403143804270874087a9b3a8a397a1977183804370438291a741a04182314031438021708740a398a198987381438043704382414031438042708740804370434031))).map Grid.toRows)
private def box10458_5_gram4_run0 : Option (Grid 12) := box10458_5_gram4_run0Rows.map Grid.ofRows
private theorem box10458_5_gram4_run0_eq : (box10458_5_gram3_left.bind (run row10458Orientation.signs 32 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240642087a9b3a8a398a397829642969286a2949271a74140314380427087406420a1978296429692867183927140314380642087a982964296928671839271a74140314380427021708740642087a9a19782964296928671839873804370439271a7414031438042702170874087a960a8a19782b6a094b254b4a37183a741403143804270874087a9b3a8a397a1977183804370438291a741a04182314031438021708740a398a198987381438043704382414031438042708740804370434031)) = box10458_5_gram4_run0 := by decide +kernel

private def box10458_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram4_run0.bind (run row10458Orientation.signs 32 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240642087a9b3a8a398a397829642969286a2949271a74140314380427087406420a1978296429692867183927140314380642087a982964296928671839271a74140314380427021708740642087a9a19782964296928671839873804370439271a7414031438042702170874087a960a8a19782b6a094b254b4a37183a7414031))).map Grid.toRows)
private def box10458_5_gram4_run32 : Option (Grid 12) := box10458_5_gram4_run32Rows.map Grid.ofRows
private theorem box10458_5_gram4_run32_eq : (box10458_5_gram4_run0.bind (run row10458Orientation.signs 32 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240642087a9b3a8a398a397829642969286a2949271a74140314380427087406420a1978296429692867183927140314380642087a982964296928671839271a74140314380427021708740642087a9a19782964296928671839873804370439271a7414031438042702170874087a960a8a19782b6a094b254b4a37183a7414031)) = box10458_5_gram4_run32 := by decide +kernel

private def box10458_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram4_run32.bind (run row10458Orientation.signs 32 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240642087a9b3a8a398a397829642969286a2949271a74140314380427087406420a1978296429692867183927140314380642087a982964296928671839271a741))).map Grid.toRows)
private def box10458_5_gram4_run64 : Option (Grid 12) := box10458_5_gram4_run64Rows.map Grid.ofRows
private theorem box10458_5_gram4_run64_eq : (box10458_5_gram4_run32.bind (run row10458Orientation.signs 32 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240642087a9b3a8a398a397829642969286a2949271a74140314380427087406420a1978296429692867183927140314380642087a982964296928671839271a741)) = box10458_5_gram4_run64 := by decide +kernel

private def box10458_5_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram4_run64.bind (run row10458Orientation.signs 32 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240))).map Grid.toRows)
private def box10458_5_gram4_run96 : Option (Grid 12) := box10458_5_gram4_run96Rows.map Grid.ofRows
private theorem box10458_5_gram4_run96_eq : (box10458_5_gram4_run64.bind (run row10458Orientation.signs 32 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240)) = box10458_5_gram4_run96 := by decide +kernel

private def box10458_5_gram4_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram4_run96.bind (run row10458Orientation.signs 32 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286))).map Grid.toRows)
private def box10458_5_gram4_run128 : Option (Grid 12) := box10458_5_gram4_run128Rows.map Grid.ofRows
private theorem box10458_5_gram4_run128_eq : (box10458_5_gram4_run96.bind (run row10458Orientation.signs 32 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286)) = box10458_5_gram4_run128 := by decide +kernel

private def box10458_5_gram4_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram4_run128.bind (run row10458Orientation.signs 8 0xb4a8b3a8b0a8a3984296928698a4b062))).map Grid.toRows)
private def box10458_5_gram4_run160 : Option (Grid 12) := box10458_5_gram4_run160Rows.map Grid.ofRows
private theorem box10458_5_gram4_run160_eq : (box10458_5_gram4_run128.bind (run row10458Orientation.signs 8 0xb4a8b3a8b0a8a3984296928698a4b062)) = box10458_5_gram4_run160 := by decide +kernel

private theorem box10458_5_gram4_run : box10458_5_gram3_left.bind (run row10458Orientation.signs 168 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240642087a9b3a8a398a397829642969286a2949271a74140314380427087406420a1978296429692867183927140314380642087a982964296928671839271a74140314380427021708740642087a9a19782964296928671839873804370439271a7414031438042702170874087a960a8a19782b6a094b254b4a37183a741403143804270874087a9b3a8a397a1977183804370438291a741a04182314031438021708740a398a198987381438043704382414031438042708740804370434031) = box10458_5_gram4_run160 :=
  run_from_eq row10458Orientation.signs 32 136 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240642087a9b3a8a398a397829642969286a2949271a74140314380427087406420a1978296429692867183927140314380642087a982964296928671839271a74140314380427021708740642087a9a19782964296928671839873804370439271a7414031438042702170874087a960a8a19782b6a094b254b4a37183a741403143804270874087a9b3a8a397a1977183804370438291a741a04182314031438021708740a398a198987381438043704382414031438042708740804370434031 box10458_5_gram4_run0_eq (run_from_eq row10458Orientation.signs 32 104 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240642087a9b3a8a398a397829642969286a2949271a74140314380427087406420a1978296429692867183927140314380642087a982964296928671839271a74140314380427021708740642087a9a19782964296928671839873804370439271a7414031438042702170874087a960a8a19782b6a094b254b4a37183a7414031 box10458_5_gram4_run32_eq (run_from_eq row10458Orientation.signs 32 72 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240642087a9b3a8a398a397829642969286a2949271a74140314380427087406420a1978296429692867183927140314380642087a982964296928671839271a741 box10458_5_gram4_run64_eq (run_from_eq row10458Orientation.signs 32 40 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240 box10458_5_gram4_run96_eq (run_from_eq row10458Orientation.signs 32 8 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286 box10458_5_gram4_run128_eq (box10458_5_gram4_run160_eq)))))

private def box10458_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram4_run160 0 0 3 9 (-140744162738134) false).map Grid.toRows)
private def box10458_5_gram4_left : Option (Grid 12) := box10458_5_gram4_leftRows.map Grid.ofRows
private theorem box10458_5_gram4_left_eq : splitChild? row10458Orientation.signs box10458_5_gram4_run160 0 0 3 9 (-140744162738134) false = box10458_5_gram4_left := by decide +kernel

private def box10458_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram4_run160 0 0 3 9 (-140744162738134) true).map Grid.toRows)
private def box10458_5_gram4_right : Option (Grid 12) := box10458_5_gram4_rightRows.map Grid.ofRows
private theorem box10458_5_gram4_right_eq : splitChild? row10458Orientation.signs box10458_5_gram4_run160 0 0 3 9 (-140744162738134) true = box10458_5_gram4_right := by decide +kernel

private def box10458_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram4_left.bind (run row10458Orientation.signs 8 0xb0a4a094a0849083b042a8b042b0b480))).map Grid.toRows)
private def box10458_5_gram5_run0 : Option (Grid 12) := box10458_5_gram5_run0Rows.map Grid.ofRows
private theorem box10458_5_gram5_run0_eq : (box10458_5_gram4_left.bind (run row10458Orientation.signs 8 0xb0a4a094a0849083b042a8b042b0b480)) = box10458_5_gram5_run0 := by decide +kernel

private theorem box10458_5_gram5_run : box10458_5_gram4_left.bind (run row10458Orientation.signs 8 0xb0a4a094a0849083b042a8b042b0b480) = box10458_5_gram5_run0 :=
  box10458_5_gram5_run0_eq

def box10458_5_gram5 : Tree 12 := .close 8 0xb0a4a094a0849083b042a8b042b0b480
private theorem box10458_5_gram5_checked : box10458_5_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box10458_5_gram5_run (by decide +kernel)

private def box10458_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram4_right.bind (run row10458Orientation.signs 5 0xb3a4b4a3b342b4803240))).map Grid.toRows)
private def box10458_5_gram6_run0 : Option (Grid 12) := box10458_5_gram6_run0Rows.map Grid.ofRows
private theorem box10458_5_gram6_run0_eq : (box10458_5_gram4_right.bind (run row10458Orientation.signs 5 0xb3a4b4a3b342b4803240)) = box10458_5_gram6_run0 := by decide +kernel

private theorem box10458_5_gram6_run : box10458_5_gram4_right.bind (run row10458Orientation.signs 5 0xb3a4b4a3b342b4803240) = box10458_5_gram6_run0 :=
  box10458_5_gram6_run0_eq

def box10458_5_gram6 : Tree 12 := .close 5 0xb3a4b4a3b342b4803240
private theorem box10458_5_gram6_checked : box10458_5_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box10458_5_gram6_run (by decide +kernel)

def box10458_5_gram4 : Tree 12 := .split 168 0xb4a8b3a8b0a8a3984296928698a4b0629271a8b0ba80642086ba829642969286a094b4a3b2a37183a043b06292714031a8b0ba804380427087403240642087a9b3a8b0a8a398a397a2b6829642969286a294a094b084b4a3b2a371839873a043b0629271a741403143804270217087403240642087a9a09882964296a2869286a294b2a3718398738043704390723240642087a9b3a8a398a397829642969286a2949271a74140314380427087406420a1978296429692867183927140314380642087a982964296928671839271a74140314380427021708740642087a9a19782964296928671839873804370439271a7414031438042702170874087a960a8a19782b6a094b254b4a37183a741403143804270874087a9b3a8a397a1977183804370438291a741a04182314031438021708740a398a198987381438043704382414031438042708740804370434031 3 9 (-140744162738134) box10458_5_gram5 box10458_5_gram6
private theorem box10458_5_gram4_checked : box10458_5_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box10458_5_gram4_run box10458_5_gram4_left_eq box10458_5_gram4_right_eq box10458_5_gram5_checked box10458_5_gram6_checked

private def box10458_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram3_right.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_5_gram7_run0 : Option (Grid 12) := box10458_5_gram7_run0Rows.map Grid.ofRows
private theorem box10458_5_gram7_run0_eq : (box10458_5_gram3_right.bind (run row10458Orientation.signs 1 0x9043)) = box10458_5_gram7_run0 := by decide +kernel

private theorem box10458_5_gram7_run : box10458_5_gram3_right.bind (run row10458Orientation.signs 1 0x9043) = box10458_5_gram7_run0 :=
  box10458_5_gram7_run0_eq

def box10458_5_gram7 : Tree 12 := .close 1 0x9043
private theorem box10458_5_gram7_checked : box10458_5_gram7.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box10458_5_gram7_run (by decide +kernel)

def box10458_5_gram3 : Tree 12 := .split 0 0x0 3 4 (87655359715458) box10458_5_gram4 box10458_5_gram7
private theorem box10458_5_gram3_checked : box10458_5_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box10458_5_gram3_run box10458_5_gram3_left_eq box10458_5_gram3_right_eq box10458_5_gram4_checked box10458_5_gram7_checked

def box10458_5_gram1 : Tree 12 := .split 8 0x43804031438040314380403190834391 3 9 (-162743898623415) box10458_5_gram2 box10458_5_gram3
private theorem box10458_5_gram1_checked : box10458_5_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_5_gram1_run box10458_5_gram1_left_eq box10458_5_gram1_right_eq box10458_5_gram2_checked box10458_5_gram3_checked

private def box10458_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram0_right.bind (run row10458Orientation.signs 10 0x4031438043104031438043104031438040314380))).map Grid.toRows)
private def box10458_5_gram8_run0 : Option (Grid 12) := box10458_5_gram8_run0Rows.map Grid.ofRows
private theorem box10458_5_gram8_run0_eq : (box10458_5_gram0_right.bind (run row10458Orientation.signs 10 0x4031438043104031438043104031438040314380)) = box10458_5_gram8_run0 := by decide +kernel

private theorem box10458_5_gram8_run : box10458_5_gram0_right.bind (run row10458Orientation.signs 10 0x4031438043104031438043104031438040314380) = box10458_5_gram8_run0 :=
  box10458_5_gram8_run0_eq

private def box10458_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram8_run0 0 0 3 4 (93671218233740) false).map Grid.toRows)
private def box10458_5_gram8_left : Option (Grid 12) := box10458_5_gram8_leftRows.map Grid.ofRows
private theorem box10458_5_gram8_left_eq : splitChild? row10458Orientation.signs box10458_5_gram8_run0 0 0 3 4 (93671218233740) false = box10458_5_gram8_left := by decide +kernel

private def box10458_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram8_run0 0 0 3 4 (93671218233740) true).map Grid.toRows)
private def box10458_5_gram8_right : Option (Grid 12) := box10458_5_gram8_rightRows.map Grid.ofRows
private theorem box10458_5_gram8_right_eq : splitChild? row10458Orientation.signs box10458_5_gram8_run0 0 0 3 4 (93671218233740) true = box10458_5_gram8_right := by decide +kernel

private def box10458_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram8_left.bind (run row10458Orientation.signs 9 0x907143803270217087407043904140314380))).map Grid.toRows)
private def box10458_5_gram9_run0 : Option (Grid 12) := box10458_5_gram9_run0Rows.map Grid.ofRows
private theorem box10458_5_gram9_run0_eq : (box10458_5_gram8_left.bind (run row10458Orientation.signs 9 0x907143803270217087407043904140314380)) = box10458_5_gram9_run0 := by decide +kernel

private theorem box10458_5_gram9_run : box10458_5_gram8_left.bind (run row10458Orientation.signs 9 0x907143803270217087407043904140314380) = box10458_5_gram9_run0 :=
  box10458_5_gram9_run0_eq

private def box10458_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram9_run0 0 0 3 9 (-74744955082291) false).map Grid.toRows)
private def box10458_5_gram9_left : Option (Grid 12) := box10458_5_gram9_leftRows.map Grid.ofRows
private theorem box10458_5_gram9_left_eq : splitChild? row10458Orientation.signs box10458_5_gram9_run0 0 0 3 9 (-74744955082291) false = box10458_5_gram9_left := by decide +kernel

private def box10458_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram9_run0 0 0 3 9 (-74744955082291) true).map Grid.toRows)
private def box10458_5_gram9_right : Option (Grid 12) := box10458_5_gram9_rightRows.map Grid.ofRows
private theorem box10458_5_gram9_right_eq : splitChild? row10458Orientation.signs box10458_5_gram9_run0 0 0 3 9 (-74744955082291) true = box10458_5_gram9_right := by decide +kernel

private def box10458_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram9_left.bind (run row10458Orientation.signs 1 0x9031))).map Grid.toRows)
private def box10458_5_gram10_run0 : Option (Grid 12) := box10458_5_gram10_run0Rows.map Grid.ofRows
private theorem box10458_5_gram10_run0_eq : (box10458_5_gram9_left.bind (run row10458Orientation.signs 1 0x9031)) = box10458_5_gram10_run0 := by decide +kernel

private theorem box10458_5_gram10_run : box10458_5_gram9_left.bind (run row10458Orientation.signs 1 0x9031) = box10458_5_gram10_run0 :=
  box10458_5_gram10_run0_eq

private def box10458_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram10_run0 0 0 3 4 (70545787231155) false).map Grid.toRows)
private def box10458_5_gram10_left : Option (Grid 12) := box10458_5_gram10_leftRows.map Grid.ofRows
private theorem box10458_5_gram10_left_eq : splitChild? row10458Orientation.signs box10458_5_gram10_run0 0 0 3 4 (70545787231155) false = box10458_5_gram10_left := by decide +kernel

private def box10458_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_5_gram10_run0 0 0 3 4 (70545787231155) true).map Grid.toRows)
private def box10458_5_gram10_right : Option (Grid 12) := box10458_5_gram10_rightRows.map Grid.ofRows
private theorem box10458_5_gram10_right_eq : splitChild? row10458Orientation.signs box10458_5_gram10_run0 0 0 3 4 (70545787231155) true = box10458_5_gram10_right := by decide +kernel

private def box10458_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram10_left.bind (run row10458Orientation.signs 12 0x30a4a394a094904343809340a097a3844083907380437043))).map Grid.toRows)
private def box10458_5_gram11_run0 : Option (Grid 12) := box10458_5_gram11_run0Rows.map Grid.ofRows
private theorem box10458_5_gram11_run0_eq : (box10458_5_gram10_left.bind (run row10458Orientation.signs 12 0x30a4a394a094904343809340a097a3844083907380437043)) = box10458_5_gram11_run0 := by decide +kernel

private theorem box10458_5_gram11_run : box10458_5_gram10_left.bind (run row10458Orientation.signs 12 0x30a4a394a094904343809340a097a3844083907380437043) = box10458_5_gram11_run0 :=
  box10458_5_gram11_run0_eq

def box10458_5_gram11 : Tree 12 := .close 12 0x30a4a394a094904343809340a097a3844083907380437043
private theorem box10458_5_gram11_checked : box10458_5_gram11.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box10458_5_gram11_run (by decide +kernel)

private def box10458_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram10_right.bind (run row10458Orientation.signs 32 0x90b6b09690b4b9a4b0a4b984b4a3b480b4a898a4b062a8b0ba80b0a8b2a3a043b062a397b084b4a3b2a3b083a243a741a3413240b3a860a8a397a197a741a341a197a740a098a0424270a09471839873907387438143804370434031))).map Grid.toRows)
private def box10458_5_gram12_run0 : Option (Grid 12) := box10458_5_gram12_run0Rows.map Grid.ofRows
private theorem box10458_5_gram12_run0_eq : (box10458_5_gram10_right.bind (run row10458Orientation.signs 32 0x90b6b09690b4b9a4b0a4b984b4a3b480b4a898a4b062a8b0ba80b0a8b2a3a043b062a397b084b4a3b2a3b083a243a741a3413240b3a860a8a397a197a741a341a197a740a098a0424270a09471839873907387438143804370434031)) = box10458_5_gram12_run0 := by decide +kernel

private def box10458_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram12_run0.bind (run row10458Orientation.signs 14 0x90b6b09690b4b9a4b0a4b984b4a3b480b4a898a4b062a8b0ba80b0a8))).map Grid.toRows)
private def box10458_5_gram12_run32 : Option (Grid 12) := box10458_5_gram12_run32Rows.map Grid.ofRows
private theorem box10458_5_gram12_run32_eq : (box10458_5_gram12_run0.bind (run row10458Orientation.signs 14 0x90b6b09690b4b9a4b0a4b984b4a3b480b4a898a4b062a8b0ba80b0a8)) = box10458_5_gram12_run32 := by decide +kernel

private theorem box10458_5_gram12_run : box10458_5_gram10_right.bind (run row10458Orientation.signs 46 0x90b6b09690b4b9a4b0a4b984b4a3b480b4a898a4b062a8b0ba80b0a8b2a3a043b062a397b084b4a3b2a3b083a243a741a3413240b3a860a8a397a197a741a341a197a740a098a0424270a09471839873907387438143804370434031) = box10458_5_gram12_run32 :=
  run_from_eq row10458Orientation.signs 32 14 0x90b6b09690b4b9a4b0a4b984b4a3b480b4a898a4b062a8b0ba80b0a8b2a3a043b062a397b084b4a3b2a3b083a243a741a3413240b3a860a8a397a197a741a341a197a740a098a0424270a09471839873907387438143804370434031 box10458_5_gram12_run0_eq (box10458_5_gram12_run32_eq)

def box10458_5_gram12 : Tree 12 := .close 46 0x90b6b09690b4b9a4b0a4b984b4a3b480b4a898a4b062a8b0ba80b0a8b2a3a043b062a397b084b4a3b2a3b083a243a741a3413240b3a860a8a397a197a741a341a197a740a098a0424270a09471839873907387438143804370434031
private theorem box10458_5_gram12_checked : box10458_5_gram12.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box10458_5_gram12_run (by decide +kernel)

def box10458_5_gram10 : Tree 12 := .split 1 0x9031 3 4 (70545787231155) box10458_5_gram11 box10458_5_gram12
private theorem box10458_5_gram10_checked : box10458_5_gram10.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box10458_5_gram10_run box10458_5_gram10_left_eq box10458_5_gram10_right_eq box10458_5_gram11_checked box10458_5_gram12_checked

private def box10458_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram9_right.bind (run row10458Orientation.signs 4 0x1093907393729231))).map Grid.toRows)
private def box10458_5_gram13_run0 : Option (Grid 12) := box10458_5_gram13_run0Rows.map Grid.ofRows
private theorem box10458_5_gram13_run0_eq : (box10458_5_gram9_right.bind (run row10458Orientation.signs 4 0x1093907393729231)) = box10458_5_gram13_run0 := by decide +kernel

private theorem box10458_5_gram13_run : box10458_5_gram9_right.bind (run row10458Orientation.signs 4 0x1093907393729231) = box10458_5_gram13_run0 :=
  box10458_5_gram13_run0_eq

def box10458_5_gram13 : Tree 12 := .close 4 0x1093907393729231
private theorem box10458_5_gram13_checked : box10458_5_gram13.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box10458_5_gram13_run (by decide +kernel)

def box10458_5_gram9 : Tree 12 := .split 9 0x907143803270217087407043904140314380 3 9 (-74744955082291) box10458_5_gram10 box10458_5_gram13
private theorem box10458_5_gram9_checked : box10458_5_gram9.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box10458_5_gram9_run box10458_5_gram9_left_eq box10458_5_gram9_right_eq box10458_5_gram10_checked box10458_5_gram13_checked

private def box10458_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram8_right.bind (run row10458Orientation.signs 32 0x21808240213032102198829642969286814380439871927182714031427021706420431060a8a097829642967183827387438143a04370439271a741a34140314270324021304310a198987471838743814370434031327087404310704340314310904140314310))).map Grid.toRows)
private def box10458_5_gram14_run0 : Option (Grid 12) := box10458_5_gram14_run0Rows.map Grid.ofRows
private theorem box10458_5_gram14_run0_eq : (box10458_5_gram8_right.bind (run row10458Orientation.signs 32 0x21808240213032102198829642969286814380439871927182714031427021706420431060a8a097829642967183827387438143a04370439271a741a34140314270324021304310a198987471838743814370434031327087404310704340314310904140314310)) = box10458_5_gram14_run0 := by decide +kernel

private def box10458_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_5_gram14_run0.bind (run row10458Orientation.signs 20 0x21808240213032102198829642969286814380439871927182714031427021706420431060a8a097))).map Grid.toRows)
private def box10458_5_gram14_run32 : Option (Grid 12) := box10458_5_gram14_run32Rows.map Grid.ofRows
private theorem box10458_5_gram14_run32_eq : (box10458_5_gram14_run0.bind (run row10458Orientation.signs 20 0x21808240213032102198829642969286814380439871927182714031427021706420431060a8a097)) = box10458_5_gram14_run32 := by decide +kernel

private theorem box10458_5_gram14_run : box10458_5_gram8_right.bind (run row10458Orientation.signs 52 0x21808240213032102198829642969286814380439871927182714031427021706420431060a8a097829642967183827387438143a04370439271a741a34140314270324021304310a198987471838743814370434031327087404310704340314310904140314310) = box10458_5_gram14_run32 :=
  run_from_eq row10458Orientation.signs 32 20 0x21808240213032102198829642969286814380439871927182714031427021706420431060a8a097829642967183827387438143a04370439271a741a34140314270324021304310a198987471838743814370434031327087404310704340314310904140314310 box10458_5_gram14_run0_eq (box10458_5_gram14_run32_eq)

def box10458_5_gram14 : Tree 12 := .close 52 0x21808240213032102198829642969286814380439871927182714031427021706420431060a8a097829642967183827387438143a04370439271a741a34140314270324021304310a198987471838743814370434031327087404310704340314310904140314310
private theorem box10458_5_gram14_checked : box10458_5_gram14.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box10458_5_gram14_run (by decide +kernel)

def box10458_5_gram8 : Tree 12 := .split 10 0x4031438043104031438043104031438040314380 3 4 (93671218233740) box10458_5_gram9 box10458_5_gram14
private theorem box10458_5_gram8_checked : box10458_5_gram8.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_5_gram8_run box10458_5_gram8_left_eq box10458_5_gram8_right_eq box10458_5_gram9_checked box10458_5_gram14_checked

def box10458_5_gram0 : Tree 12 := .split 7 0x4271213086ba4297429692763270 3 9 (-118744426852853) box10458_5_gram1 box10458_5_gram8
private theorem box10458_5_gram0_checked : box10458_5_gram0.checkToFrom row10458Orientation.signs (fun _ => false) box10458_5_start = true :=
  Tree.checkToFrom_split_eq box10458_5_gram0_run box10458_5_gram0_left_eq box10458_5_gram0_right_eq box10458_5_gram1_checked box10458_5_gram8_checked

def box10458_5 : CoherenceTree 12 := .box box10458_5_gram0

theorem box10458_5_checked : box10458_5.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10458Pattern) (s := row10458Orientation.signs) (cuts := row10458Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box10458_5_gram0)
    box10458_5_start_eq box10458_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
