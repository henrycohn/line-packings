module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11145 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11145_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11145Pattern row11145Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11145_6_start : Option (Grid 12) := box11145_6_startRows.map Grid.ofRows
private theorem box11145_6_start_eq : (some (angleStart row11145Pattern row11145Cuts (206004498580110, 206373934487043))) = box11145_6_start := by decide +kernel

private def box11145_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_start.bind (run row11145Orientation.signs 19 0xb3a8938797baba97b897a89797baba9797baba9797baba9797baba97b387b8a997a8b8a7a897))).map Grid.toRows)
private def box11145_6_gram0_run0 : Option (Grid 12) := box11145_6_gram0_run0Rows.map Grid.ofRows
private theorem box11145_6_gram0_run0_eq : (box11145_6_start.bind (run row11145Orientation.signs 19 0xb3a8938797baba97b897a89797baba9797baba9797baba9797baba97b387b8a997a8b8a7a897)) = box11145_6_gram0_run0 := by decide +kernel

private theorem box11145_6_gram0_run : box11145_6_start.bind (run row11145Orientation.signs 19 0xb3a8938797baba97b897a89797baba9797baba9797baba9797baba97b387b8a997a8b8a7a897) = box11145_6_gram0_run0 :=
  box11145_6_gram0_run0_eq

private def box11145_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_6_gram0_run0 0 0 4 7 (-119127531725180) false).map Grid.toRows)
private def box11145_6_gram0_left : Option (Grid 12) := box11145_6_gram0_leftRows.map Grid.ofRows
private theorem box11145_6_gram0_left_eq : splitChild? row11145Orientation.signs box11145_6_gram0_run0 0 0 4 7 (-119127531725180) false = box11145_6_gram0_left := by decide +kernel

private def box11145_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_6_gram0_run0 0 0 4 7 (-119127531725180) true).map Grid.toRows)
private def box11145_6_gram0_right : Option (Grid 12) := box11145_6_gram0_rightRows.map Grid.ofRows
private theorem box11145_6_gram0_right_eq : splitChild? row11145Orientation.signs box11145_6_gram0_run0 0 0 4 7 (-119127531725180) true = box11145_6_gram0_right := by decide +kernel

private def box11145_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram0_left.bind (run row11145Orientation.signs 1 0x9374))).map Grid.toRows)
private def box11145_6_gram1_run0 : Option (Grid 12) := box11145_6_gram1_run0Rows.map Grid.ofRows
private theorem box11145_6_gram1_run0_eq : (box11145_6_gram0_left.bind (run row11145Orientation.signs 1 0x9374)) = box11145_6_gram1_run0 := by decide +kernel

private theorem box11145_6_gram1_run : box11145_6_gram0_left.bind (run row11145Orientation.signs 1 0x9374) = box11145_6_gram1_run0 :=
  box11145_6_gram1_run0_eq

private def box11145_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_6_gram1_run0 0 0 3 4 (75257087787432) false).map Grid.toRows)
private def box11145_6_gram1_left : Option (Grid 12) := box11145_6_gram1_leftRows.map Grid.ofRows
private theorem box11145_6_gram1_left_eq : splitChild? row11145Orientation.signs box11145_6_gram1_run0 0 0 3 4 (75257087787432) false = box11145_6_gram1_left := by decide +kernel

private def box11145_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_6_gram1_run0 0 0 3 4 (75257087787432) true).map Grid.toRows)
private def box11145_6_gram1_right : Option (Grid 12) := box11145_6_gram1_rightRows.map Grid.ofRows
private theorem box11145_6_gram1_right_eq : splitChild? row11145Orientation.signs box11145_6_gram1_run0 0 0 3 4 (75257087787432) true = box11145_6_gram1_right := by decide +kernel

private def box11145_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram1_left.bind (run row11145Orientation.signs 5 0x32109241214084734031))).map Grid.toRows)
private def box11145_6_gram2_run0 : Option (Grid 12) := box11145_6_gram2_run0Rows.map Grid.ofRows
private theorem box11145_6_gram2_run0_eq : (box11145_6_gram1_left.bind (run row11145Orientation.signs 5 0x32109241214084734031)) = box11145_6_gram2_run0 := by decide +kernel

private theorem box11145_6_gram2_run : box11145_6_gram1_left.bind (run row11145Orientation.signs 5 0x32109241214084734031) = box11145_6_gram2_run0 :=
  box11145_6_gram2_run0_eq

private def box11145_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_6_gram2_run0 0 0 4 7 (-146965077104312) false).map Grid.toRows)
private def box11145_6_gram2_left : Option (Grid 12) := box11145_6_gram2_leftRows.map Grid.ofRows
private theorem box11145_6_gram2_left_eq : splitChild? row11145Orientation.signs box11145_6_gram2_run0 0 0 4 7 (-146965077104312) false = box11145_6_gram2_left := by decide +kernel

private def box11145_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_6_gram2_run0 0 0 4 7 (-146965077104312) true).map Grid.toRows)
private def box11145_6_gram2_right : Option (Grid 12) := box11145_6_gram2_rightRows.map Grid.ofRows
private theorem box11145_6_gram2_right_eq : splitChild? row11145Orientation.signs box11145_6_gram2_run0 0 0 4 7 (-146965077104312) true = box11145_6_gram2_right := by decide +kernel

private def box11145_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram2_left.bind (run row11145Orientation.signs 2 0x73989374))).map Grid.toRows)
private def box11145_6_gram3_run0 : Option (Grid 12) := box11145_6_gram3_run0Rows.map Grid.ofRows
private theorem box11145_6_gram3_run0_eq : (box11145_6_gram2_left.bind (run row11145Orientation.signs 2 0x73989374)) = box11145_6_gram3_run0 := by decide +kernel

private theorem box11145_6_gram3_run : box11145_6_gram2_left.bind (run row11145Orientation.signs 2 0x73989374) = box11145_6_gram3_run0 :=
  box11145_6_gram3_run0_eq

def box11145_6_gram3 : Tree 12 := .close 2 0x73989374
private theorem box11145_6_gram3_checked : box11145_6_gram3.checkToFrom row11145Orientation.signs (fun _ => false) box11145_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box11145_6_gram3_run (by decide +kernel)

private def box11145_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram2_right.bind (run row11145Orientation.signs 30 0x826442938473824343923210938792b62194b2a392a3978393429241823021303210b3a9219492a3934292b6a26492a396ba96a7b2a6a674a2749174))).map Grid.toRows)
private def box11145_6_gram4_run0 : Option (Grid 12) := box11145_6_gram4_run0Rows.map Grid.ofRows
private theorem box11145_6_gram4_run0_eq : (box11145_6_gram2_right.bind (run row11145Orientation.signs 30 0x826442938473824343923210938792b62194b2a392a3978393429241823021303210b3a9219492a3934292b6a26492a396ba96a7b2a6a674a2749174)) = box11145_6_gram4_run0 := by decide +kernel

private theorem box11145_6_gram4_run : box11145_6_gram2_right.bind (run row11145Orientation.signs 30 0x826442938473824343923210938792b62194b2a392a3978393429241823021303210b3a9219492a3934292b6a26492a396ba96a7b2a6a674a2749174) = box11145_6_gram4_run0 :=
  box11145_6_gram4_run0_eq

def box11145_6_gram4 : Tree 12 := .close 30 0x826442938473824343923210938792b62194b2a392a3978393429241823021303210b3a9219492a3934292b6a26492a396ba96a7b2a6a674a2749174
private theorem box11145_6_gram4_checked : box11145_6_gram4.checkToFrom row11145Orientation.signs (fun _ => false) box11145_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box11145_6_gram4_run (by decide +kernel)

def box11145_6_gram2 : Tree 12 := .split 5 0x32109241214084734031 4 7 (-146965077104312) box11145_6_gram3 box11145_6_gram4
private theorem box11145_6_gram2_checked : box11145_6_gram2.checkToFrom row11145Orientation.signs (fun _ => false) box11145_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11145_6_gram2_run box11145_6_gram2_left_eq box11145_6_gram2_right_eq box11145_6_gram3_checked box11145_6_gram4_checked

private def box11145_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram1_right.bind (run row11145Orientation.signs 2 0x73989374))).map Grid.toRows)
private def box11145_6_gram5_run0 : Option (Grid 12) := box11145_6_gram5_run0Rows.map Grid.ofRows
private theorem box11145_6_gram5_run0_eq : (box11145_6_gram1_right.bind (run row11145Orientation.signs 2 0x73989374)) = box11145_6_gram5_run0 := by decide +kernel

private theorem box11145_6_gram5_run : box11145_6_gram1_right.bind (run row11145Orientation.signs 2 0x73989374) = box11145_6_gram5_run0 :=
  box11145_6_gram5_run0_eq

def box11145_6_gram5 : Tree 12 := .close 2 0x73989374
private theorem box11145_6_gram5_checked : box11145_6_gram5.checkToFrom row11145Orientation.signs (fun _ => false) box11145_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box11145_6_gram5_run (by decide +kernel)

def box11145_6_gram1 : Tree 12 := .split 1 0x9374 3 4 (75257087787432) box11145_6_gram2 box11145_6_gram5
private theorem box11145_6_gram1_checked : box11145_6_gram1.checkToFrom row11145Orientation.signs (fun _ => false) box11145_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11145_6_gram1_run box11145_6_gram1_left_eq box11145_6_gram1_right_eq box11145_6_gram2_checked box11145_6_gram5_checked

private def box11145_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram0_right.bind (run row11145Orientation.signs 2 0x96baa674))).map Grid.toRows)
private def box11145_6_gram6_run0 : Option (Grid 12) := box11145_6_gram6_run0Rows.map Grid.ofRows
private theorem box11145_6_gram6_run0_eq : (box11145_6_gram0_right.bind (run row11145Orientation.signs 2 0x96baa674)) = box11145_6_gram6_run0 := by decide +kernel

private theorem box11145_6_gram6_run : box11145_6_gram0_right.bind (run row11145Orientation.signs 2 0x96baa674) = box11145_6_gram6_run0 :=
  box11145_6_gram6_run0_eq

private def box11145_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_6_gram6_run0 0 0 3 4 (101688156262597) false).map Grid.toRows)
private def box11145_6_gram6_left : Option (Grid 12) := box11145_6_gram6_leftRows.map Grid.ofRows
private theorem box11145_6_gram6_left_eq : splitChild? row11145Orientation.signs box11145_6_gram6_run0 0 0 3 4 (101688156262597) false = box11145_6_gram6_left := by decide +kernel

private def box11145_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_6_gram6_run0 0 0 3 4 (101688156262597) true).map Grid.toRows)
private def box11145_6_gram6_right : Option (Grid 12) := box11145_6_gram6_rightRows.map Grid.ofRows
private theorem box11145_6_gram6_right_eq : splitChild? row11145Orientation.signs box11145_6_gram6_run0 0 0 3 4 (101688156262597) true = box11145_6_gram6_right := by decide +kernel

private def box11145_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram6_left.bind (run row11145Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11145_6_gram7_run0 : Option (Grid 12) := box11145_6_gram7_run0Rows.map Grid.ofRows
private theorem box11145_6_gram7_run0_eq : (box11145_6_gram6_left.bind (run row11145Orientation.signs 3 0x321021404031)) = box11145_6_gram7_run0 := by decide +kernel

private theorem box11145_6_gram7_run : box11145_6_gram6_left.bind (run row11145Orientation.signs 3 0x321021404031) = box11145_6_gram7_run0 :=
  box11145_6_gram7_run0_eq

private def box11145_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_6_gram7_run0 0 0 4 7 (-77872979524856) false).map Grid.toRows)
private def box11145_6_gram7_left : Option (Grid 12) := box11145_6_gram7_leftRows.map Grid.ofRows
private theorem box11145_6_gram7_left_eq : splitChild? row11145Orientation.signs box11145_6_gram7_run0 0 0 4 7 (-77872979524856) false = box11145_6_gram7_left := by decide +kernel

private def box11145_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_6_gram7_run0 0 0 4 7 (-77872979524856) true).map Grid.toRows)
private def box11145_6_gram7_right : Option (Grid 12) := box11145_6_gram7_rightRows.map Grid.ofRows
private theorem box11145_6_gram7_right_eq : splitChild? row11145Orientation.signs box11145_6_gram7_run0 0 0 4 7 (-77872979524856) true = box11145_6_gram7_right := by decide +kernel

private def box11145_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram7_left.bind (run row11145Orientation.signs 32 0x32bab3a9b3a8ba97b897a89797839342213032109387329492a397839342213032109387329492a39783934221303210938732949783934221303210938732949783934221303210938732949783934221303210938732949783934221303210938732949783934221309387329497839342938732949783934232a992b6a26492a396ba92b6b2a6a276a6747264))).map Grid.toRows)
private def box11145_6_gram8_run0 : Option (Grid 12) := box11145_6_gram8_run0Rows.map Grid.ofRows
private theorem box11145_6_gram8_run0_eq : (box11145_6_gram7_left.bind (run row11145Orientation.signs 32 0x32bab3a9b3a8ba97b897a89797839342213032109387329492a397839342213032109387329492a39783934221303210938732949783934221303210938732949783934221303210938732949783934221303210938732949783934221303210938732949783934221309387329497839342938732949783934232a992b6a26492a396ba92b6b2a6a276a6747264)) = box11145_6_gram8_run0 := by decide +kernel

private def box11145_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram8_run0.bind (run row11145Orientation.signs 32 0x32bab3a9b3a8ba97b897a89797839342213032109387329492a397839342213032109387329492a39783934221303210938732949783934221303210938732949783934221303210938732949783))).map Grid.toRows)
private def box11145_6_gram8_run32 : Option (Grid 12) := box11145_6_gram8_run32Rows.map Grid.ofRows
private theorem box11145_6_gram8_run32_eq : (box11145_6_gram8_run0.bind (run row11145Orientation.signs 32 0x32bab3a9b3a8ba97b897a89797839342213032109387329492a397839342213032109387329492a39783934221303210938732949783934221303210938732949783934221303210938732949783)) = box11145_6_gram8_run32 := by decide +kernel

private def box11145_6_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram8_run32.bind (run row11145Orientation.signs 7 0x32bab3a9b3a8ba97b897a8979783))).map Grid.toRows)
private def box11145_6_gram8_run64 : Option (Grid 12) := box11145_6_gram8_run64Rows.map Grid.ofRows
private theorem box11145_6_gram8_run64_eq : (box11145_6_gram8_run32.bind (run row11145Orientation.signs 7 0x32bab3a9b3a8ba97b897a8979783)) = box11145_6_gram8_run64 := by decide +kernel

private theorem box11145_6_gram8_run : box11145_6_gram7_left.bind (run row11145Orientation.signs 71 0x32bab3a9b3a8ba97b897a89797839342213032109387329492a397839342213032109387329492a39783934221303210938732949783934221303210938732949783934221303210938732949783934221303210938732949783934221303210938732949783934221309387329497839342938732949783934232a992b6a26492a396ba92b6b2a6a276a6747264) = box11145_6_gram8_run64 :=
  run_from_eq row11145Orientation.signs 32 39 0x32bab3a9b3a8ba97b897a89797839342213032109387329492a397839342213032109387329492a39783934221303210938732949783934221303210938732949783934221303210938732949783934221303210938732949783934221303210938732949783934221309387329497839342938732949783934232a992b6a26492a396ba92b6b2a6a276a6747264 box11145_6_gram8_run0_eq (run_from_eq row11145Orientation.signs 32 7 0x32bab3a9b3a8ba97b897a89797839342213032109387329492a397839342213032109387329492a39783934221303210938732949783934221303210938732949783934221303210938732949783 box11145_6_gram8_run32_eq (box11145_6_gram8_run64_eq))

private def box11145_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_6_gram8_run64 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11145_6_gram8_left : Option (Grid 12) := box11145_6_gram8_leftRows.map Grid.ofRows
private theorem box11145_6_gram8_left_eq : splitChild? row11145Orientation.signs box11145_6_gram8_run64 0 0 3 4 (60876132174287) false = box11145_6_gram8_left := by decide +kernel

private def box11145_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_6_gram8_run64 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11145_6_gram8_right : Option (Grid 12) := box11145_6_gram8_rightRows.map Grid.ofRows
private theorem box11145_6_gram8_right_eq : splitChild? row11145Orientation.signs box11145_6_gram8_run64 0 0 3 4 (60876132174287) true = box11145_6_gram8_right := by decide +kernel

private def box11145_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram8_left.bind (run row11145Orientation.signs 13 0x321032bab3a9b2942194ba649243b47291729342726121303210))).map Grid.toRows)
private def box11145_6_gram9_run0 : Option (Grid 12) := box11145_6_gram9_run0Rows.map Grid.ofRows
private theorem box11145_6_gram9_run0_eq : (box11145_6_gram8_left.bind (run row11145Orientation.signs 13 0x321032bab3a9b2942194ba649243b47291729342726121303210)) = box11145_6_gram9_run0 := by decide +kernel

private theorem box11145_6_gram9_run : box11145_6_gram8_left.bind (run row11145Orientation.signs 13 0x321032bab3a9b2942194ba649243b47291729342726121303210) = box11145_6_gram9_run0 :=
  box11145_6_gram9_run0_eq

def box11145_6_gram9 : Tree 12 := .close 13 0x321032bab3a9b2942194ba649243b47291729342726121303210
private theorem box11145_6_gram9_checked : box11145_6_gram9.checkToFrom row11145Orientation.signs (fun _ => false) box11145_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box11145_6_gram9_run (by decide +kernel)

private def box11145_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram8_right.bind (run row11145Orientation.signs 7 0x4032324142314031432121303210))).map Grid.toRows)
private def box11145_6_gram10_run0 : Option (Grid 12) := box11145_6_gram10_run0Rows.map Grid.ofRows
private theorem box11145_6_gram10_run0_eq : (box11145_6_gram8_right.bind (run row11145Orientation.signs 7 0x4032324142314031432121303210)) = box11145_6_gram10_run0 := by decide +kernel

private theorem box11145_6_gram10_run : box11145_6_gram8_right.bind (run row11145Orientation.signs 7 0x4032324142314031432121303210) = box11145_6_gram10_run0 :=
  box11145_6_gram10_run0_eq

def box11145_6_gram10 : Tree 12 := .close 7 0x4032324142314031432121303210
private theorem box11145_6_gram10_checked : box11145_6_gram10.checkToFrom row11145Orientation.signs (fun _ => false) box11145_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box11145_6_gram10_run (by decide +kernel)

def box11145_6_gram8 : Tree 12 := .split 71 0x32bab3a9b3a8ba97b897a89797839342213032109387329492a397839342213032109387329492a39783934221303210938732949783934221303210938732949783934221303210938732949783934221303210938732949783934221303210938732949783934221309387329497839342938732949783934232a992b6a26492a396ba92b6b2a6a276a6747264 3 4 (60876132174287) box11145_6_gram9 box11145_6_gram10
private theorem box11145_6_gram8_checked : box11145_6_gram8.checkToFrom row11145Orientation.signs (fun _ => false) box11145_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box11145_6_gram8_run box11145_6_gram8_left_eq box11145_6_gram8_right_eq box11145_6_gram9_checked box11145_6_gram10_checked

private def box11145_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram7_right.bind (run row11145Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11145_6_gram11_run0 : Option (Grid 12) := box11145_6_gram11_run0Rows.map Grid.ofRows
private theorem box11145_6_gram11_run0_eq : (box11145_6_gram7_right.bind (run row11145Orientation.signs 2 0xa065a674)) = box11145_6_gram11_run0 := by decide +kernel

private theorem box11145_6_gram11_run : box11145_6_gram7_right.bind (run row11145Orientation.signs 2 0xa065a674) = box11145_6_gram11_run0 :=
  box11145_6_gram11_run0_eq

def box11145_6_gram11 : Tree 12 := .close 2 0xa065a674
private theorem box11145_6_gram11_checked : box11145_6_gram11.checkToFrom row11145Orientation.signs (fun _ => false) box11145_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box11145_6_gram11_run (by decide +kernel)

def box11145_6_gram7 : Tree 12 := .split 3 0x321021404031 4 7 (-77872979524856) box11145_6_gram8 box11145_6_gram11
private theorem box11145_6_gram7_checked : box11145_6_gram7.checkToFrom row11145Orientation.signs (fun _ => false) box11145_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box11145_6_gram7_run box11145_6_gram7_left_eq box11145_6_gram7_right_eq box11145_6_gram8_checked box11145_6_gram11_checked

private def box11145_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_6_gram6_right.bind (run row11145Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11145_6_gram12_run0 : Option (Grid 12) := box11145_6_gram12_run0Rows.map Grid.ofRows
private theorem box11145_6_gram12_run0_eq : (box11145_6_gram6_right.bind (run row11145Orientation.signs 1 0x3041)) = box11145_6_gram12_run0 := by decide +kernel

private theorem box11145_6_gram12_run : box11145_6_gram6_right.bind (run row11145Orientation.signs 1 0x3041) = box11145_6_gram12_run0 :=
  box11145_6_gram12_run0_eq

def box11145_6_gram12 : Tree 12 := .close 1 0x3041
private theorem box11145_6_gram12_checked : box11145_6_gram12.checkToFrom row11145Orientation.signs (fun _ => false) box11145_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box11145_6_gram12_run (by decide +kernel)

def box11145_6_gram6 : Tree 12 := .split 2 0x96baa674 3 4 (101688156262597) box11145_6_gram7 box11145_6_gram12
private theorem box11145_6_gram6_checked : box11145_6_gram6.checkToFrom row11145Orientation.signs (fun _ => false) box11145_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11145_6_gram6_run box11145_6_gram6_left_eq box11145_6_gram6_right_eq box11145_6_gram7_checked box11145_6_gram12_checked

def box11145_6_gram0 : Tree 12 := .split 19 0xb3a8938797baba97b897a89797baba9797baba9797baba9797baba97b387b8a997a8b8a7a897 4 7 (-119127531725180) box11145_6_gram1 box11145_6_gram6
private theorem box11145_6_gram0_checked : box11145_6_gram0.checkToFrom row11145Orientation.signs (fun _ => false) box11145_6_start = true :=
  Tree.checkToFrom_split_eq box11145_6_gram0_run box11145_6_gram0_left_eq box11145_6_gram0_right_eq box11145_6_gram1_checked box11145_6_gram6_checked

def box11145_6 : CoherenceTree 12 := .box box11145_6_gram0

theorem box11145_6_checked : box11145_6.withAngles row11145Pattern row11145Orientation.signs row11145Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11145Pattern) (s := row11145Orientation.signs) (cuts := row11145Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11145_6_gram0)
    box11145_6_start_eq box11145_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
