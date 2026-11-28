module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.Bounds

/-! # Gram checks for row 26397 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram0_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
private def box26397_13_gram1_run0 : Option (Grid 12) := box26397_13_gram1_run0Rows.map Grid.ofRows
private theorem box26397_13_gram1_run0_eq : (box26397_13_gram0_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_13_gram1_run0 := by decide +kernel

private theorem box26397_13_gram1_run : box26397_13_gram0_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_13_gram1_run0 :=
  box26397_13_gram1_run0_eq

private def box26397_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram1_run0 0 0 2 4 (-105598830467479) false).map Grid.toRows)
private def box26397_13_gram1_left : Option (Grid 12) := box26397_13_gram1_leftRows.map Grid.ofRows
private theorem box26397_13_gram1_left_eq : splitChild? row26397Orientation.signs box26397_13_gram1_run0 0 0 2 4 (-105598830467479) false = box26397_13_gram1_left := by decide +kernel

private def box26397_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram1_run0 0 0 2 4 (-105598830467479) true).map Grid.toRows)
private def box26397_13_gram1_right : Option (Grid 12) := box26397_13_gram1_rightRows.map Grid.ofRows
private theorem box26397_13_gram1_right_eq : splitChild? row26397Orientation.signs box26397_13_gram1_run0 0 0 2 4 (-105598830467479) true = box26397_13_gram1_right := by decide +kernel

private def box26397_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram1_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_13_gram2_run0 : Option (Grid 12) := box26397_13_gram2_run0Rows.map Grid.ofRows
private theorem box26397_13_gram2_run0_eq : (box26397_13_gram1_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_13_gram2_run0 := by decide +kernel

private theorem box26397_13_gram2_run : box26397_13_gram1_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_13_gram2_run0 :=
  box26397_13_gram2_run0_eq

private def box26397_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram2_run0 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box26397_13_gram2_left : Option (Grid 12) := box26397_13_gram2_leftRows.map Grid.ofRows
private theorem box26397_13_gram2_left_eq : splitChild? row26397Orientation.signs box26397_13_gram2_run0 0 0 4 7 (-163640562402262) false = box26397_13_gram2_left := by decide +kernel

private def box26397_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram2_run0 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box26397_13_gram2_right : Option (Grid 12) := box26397_13_gram2_rightRows.map Grid.ofRows
private theorem box26397_13_gram2_right_eq : splitChild? row26397Orientation.signs box26397_13_gram2_run0 0 0 4 7 (-163640562402262) true = box26397_13_gram2_right := by decide +kernel

private def box26397_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram2_left.bind (run row26397Orientation.signs 3 0x73a97394a784))).map Grid.toRows)
private def box26397_13_gram3_run0 : Option (Grid 12) := box26397_13_gram3_run0Rows.map Grid.ofRows
private theorem box26397_13_gram3_run0_eq : (box26397_13_gram2_left.bind (run row26397Orientation.signs 3 0x73a97394a784)) = box26397_13_gram3_run0 := by decide +kernel

private theorem box26397_13_gram3_run : box26397_13_gram2_left.bind (run row26397Orientation.signs 3 0x73a97394a784) = box26397_13_gram3_run0 :=
  box26397_13_gram3_run0_eq

def box26397_13_gram3 : Tree 12 := .close 3 0x73a97394a784
private theorem box26397_13_gram3_checked : box26397_13_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram3_run (by decide +kernel)

private theorem box26397_13_gram4_run : box26397_13_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram2_right

private def box26397_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram2_right 0 0 2 4 (-137337993850792) false).map Grid.toRows)
private def box26397_13_gram4_left : Option (Grid 12) := box26397_13_gram4_leftRows.map Grid.ofRows
private theorem box26397_13_gram4_left_eq : splitChild? row26397Orientation.signs box26397_13_gram2_right 0 0 2 4 (-137337993850792) false = box26397_13_gram4_left := by decide +kernel

private def box26397_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram2_right 0 0 2 4 (-137337993850792) true).map Grid.toRows)
private def box26397_13_gram4_right : Option (Grid 12) := box26397_13_gram4_rightRows.map Grid.ofRows
private theorem box26397_13_gram4_right_eq : splitChild? row26397Orientation.signs box26397_13_gram2_right 0 0 2 4 (-137337993850792) true = box26397_13_gram4_right := by decide +kernel

private def box26397_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_13_gram5_run0 : Option (Grid 12) := box26397_13_gram5_run0Rows.map Grid.ofRows
private theorem box26397_13_gram5_run0_eq : (box26397_13_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_13_gram5_run0 := by decide +kernel

private theorem box26397_13_gram5_run : box26397_13_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_13_gram5_run0 :=
  box26397_13_gram5_run0_eq

def box26397_13_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_13_gram5_checked : box26397_13_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram5_run (by decide +kernel)

private def box26397_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram4_right.bind (run row26397Orientation.signs 5 0x91326394967492747642))).map Grid.toRows)
private def box26397_13_gram6_run0 : Option (Grid 12) := box26397_13_gram6_run0Rows.map Grid.ofRows
private theorem box26397_13_gram6_run0_eq : (box26397_13_gram4_right.bind (run row26397Orientation.signs 5 0x91326394967492747642)) = box26397_13_gram6_run0 := by decide +kernel

private theorem box26397_13_gram6_run : box26397_13_gram4_right.bind (run row26397Orientation.signs 5 0x91326394967492747642) = box26397_13_gram6_run0 :=
  box26397_13_gram6_run0_eq

private def box26397_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram6_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box26397_13_gram6_left : Option (Grid 12) := box26397_13_gram6_leftRows.map Grid.ofRows
private theorem box26397_13_gram6_left_eq : splitChild? row26397Orientation.signs box26397_13_gram6_run0 0 0 4 7 (-140980850685607) false = box26397_13_gram6_left := by decide +kernel

private def box26397_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram6_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box26397_13_gram6_right : Option (Grid 12) := box26397_13_gram6_rightRows.map Grid.ofRows
private theorem box26397_13_gram6_right_eq : splitChild? row26397Orientation.signs box26397_13_gram6_run0 0 0 4 7 (-140980850685607) true = box26397_13_gram6_right := by decide +kernel

private def box26397_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram6_left.bind (run row26397Orientation.signs 32 0xb2a5a2b4ba84b264a2735273b462b27171b8b7a8b4a873a8a497b1a5847585a4ba8475848574b26475a3a793ba738473a1437132b471b4a873a854b7a4978475b175719475848574736475a3a793ba73913271328471634075a954a9a497b487b3876394329471946094a78496749274736471647642))).map Grid.toRows)
private def box26397_13_gram7_run0 : Option (Grid 12) := box26397_13_gram7_run0Rows.map Grid.ofRows
private theorem box26397_13_gram7_run0_eq : (box26397_13_gram6_left.bind (run row26397Orientation.signs 32 0xb2a5a2b4ba84b264a2735273b462b27171b8b7a8b4a873a8a497b1a5847585a4ba8475848574b26475a3a793ba738473a1437132b471b4a873a854b7a4978475b175719475848574736475a3a793ba73913271328471634075a954a9a497b487b3876394329471946094a78496749274736471647642)) = box26397_13_gram7_run0 := by decide +kernel

private def box26397_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram7_run0.bind (run row26397Orientation.signs 27 0xb2a5a2b4ba84b264a2735273b462b27171b8b7a8b4a873a8a497b1a5847585a4ba8475848574b26475a3a793ba738473a1437132b471))).map Grid.toRows)
private def box26397_13_gram7_run32 : Option (Grid 12) := box26397_13_gram7_run32Rows.map Grid.ofRows
private theorem box26397_13_gram7_run32_eq : (box26397_13_gram7_run0.bind (run row26397Orientation.signs 27 0xb2a5a2b4ba84b264a2735273b462b27171b8b7a8b4a873a8a497b1a5847585a4ba8475848574b26475a3a793ba738473a1437132b471)) = box26397_13_gram7_run32 := by decide +kernel

private theorem box26397_13_gram7_run : box26397_13_gram6_left.bind (run row26397Orientation.signs 59 0xb2a5a2b4ba84b264a2735273b462b27171b8b7a8b4a873a8a497b1a5847585a4ba8475848574b26475a3a793ba738473a1437132b471b4a873a854b7a4978475b175719475848574736475a3a793ba73913271328471634075a954a9a497b487b3876394329471946094a78496749274736471647642) = box26397_13_gram7_run32 :=
  run_from_eq row26397Orientation.signs 32 27 0xb2a5a2b4ba84b264a2735273b462b27171b8b7a8b4a873a8a497b1a5847585a4ba8475848574b26475a3a793ba738473a1437132b471b4a873a854b7a4978475b175719475848574736475a3a793ba73913271328471634075a954a9a497b487b3876394329471946094a78496749274736471647642 box26397_13_gram7_run0_eq (box26397_13_gram7_run32_eq)

def box26397_13_gram7 : Tree 12 := .close 59 0xb2a5a2b4ba84b264a2735273b462b27171b8b7a8b4a873a8a497b1a5847585a4ba8475848574b26475a3a793ba738473a1437132b471b4a873a854b7a4978475b175719475848574736475a3a793ba73913271328471634075a954a9a497b487b3876394329471946094a78496749274736471647642
private theorem box26397_13_gram7_checked : box26397_13_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram7_run (by decide +kernel)

private def box26397_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram6_right.bind (run row26397Orientation.signs 23 0xb043b4717132b387b165719470947184b9647364529390429132b471847163406394719460949674927471647642))).map Grid.toRows)
private def box26397_13_gram8_run0 : Option (Grid 12) := box26397_13_gram8_run0Rows.map Grid.ofRows
private theorem box26397_13_gram8_run0_eq : (box26397_13_gram6_right.bind (run row26397Orientation.signs 23 0xb043b4717132b387b165719470947184b9647364529390429132b471847163406394719460949674927471647642)) = box26397_13_gram8_run0 := by decide +kernel

private theorem box26397_13_gram8_run : box26397_13_gram6_right.bind (run row26397Orientation.signs 23 0xb043b4717132b387b165719470947184b9647364529390429132b471847163406394719460949674927471647642) = box26397_13_gram8_run0 :=
  box26397_13_gram8_run0_eq

private def box26397_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram8_run0 0 0 2 4 (-121468412159136) false).map Grid.toRows)
private def box26397_13_gram8_left : Option (Grid 12) := box26397_13_gram8_leftRows.map Grid.ofRows
private theorem box26397_13_gram8_left_eq : splitChild? row26397Orientation.signs box26397_13_gram8_run0 0 0 2 4 (-121468412159136) false = box26397_13_gram8_left := by decide +kernel

private def box26397_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram8_run0 0 0 2 4 (-121468412159136) true).map Grid.toRows)
private def box26397_13_gram8_right : Option (Grid 12) := box26397_13_gram8_rightRows.map Grid.ofRows
private theorem box26397_13_gram8_right_eq : splitChild? row26397Orientation.signs box26397_13_gram8_run0 0 0 2 4 (-121468412159136) true = box26397_13_gram8_right := by decide +kernel

private def box26397_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram8_left.bind (run row26397Orientation.signs 32 0xb764764274a9a4b8b7a884b7ba97b497b976b476b9a5b781b471b960964095405410b7a8ba97b9a5a7935093b083ba73807390427132b781b051b96095405410b387b187609496749274736450937642904254327132b051b3217321502132402140))).map Grid.toRows)
private def box26397_13_gram9_run0 : Option (Grid 12) := box26397_13_gram9_run0Rows.map Grid.ofRows
private theorem box26397_13_gram9_run0_eq : (box26397_13_gram8_left.bind (run row26397Orientation.signs 32 0xb764764274a9a4b8b7a884b7ba97b497b976b476b9a5b781b471b960964095405410b7a8ba97b9a5a7935093b083ba73807390427132b781b051b96095405410b387b187609496749274736450937642904254327132b051b3217321502132402140)) = box26397_13_gram9_run0 := by decide +kernel

private def box26397_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram9_run0.bind (run row26397Orientation.signs 17 0xb764764274a9a4b8b7a884b7ba97b497b976b476b9a5b781b471b960964095405410))).map Grid.toRows)
private def box26397_13_gram9_run32 : Option (Grid 12) := box26397_13_gram9_run32Rows.map Grid.ofRows
private theorem box26397_13_gram9_run32_eq : (box26397_13_gram9_run0.bind (run row26397Orientation.signs 17 0xb764764274a9a4b8b7a884b7ba97b497b976b476b9a5b781b471b960964095405410)) = box26397_13_gram9_run32 := by decide +kernel

private theorem box26397_13_gram9_run : box26397_13_gram8_left.bind (run row26397Orientation.signs 49 0xb764764274a9a4b8b7a884b7ba97b497b976b476b9a5b781b471b960964095405410b7a8ba97b9a5a7935093b083ba73807390427132b781b051b96095405410b387b187609496749274736450937642904254327132b051b3217321502132402140) = box26397_13_gram9_run32 :=
  run_from_eq row26397Orientation.signs 32 17 0xb764764274a9a4b8b7a884b7ba97b497b976b476b9a5b781b471b960964095405410b7a8ba97b9a5a7935093b083ba73807390427132b781b051b96095405410b387b187609496749274736450937642904254327132b051b3217321502132402140 box26397_13_gram9_run0_eq (box26397_13_gram9_run32_eq)

def box26397_13_gram9 : Tree 12 := .close 49 0xb764764274a9a4b8b7a884b7ba97b497b976b476b9a5b781b471b960964095405410b7a8ba97b9a5a7935093b083ba73807390427132b781b051b96095405410b387b187609496749274736450937642904254327132b051b3217321502132402140
private theorem box26397_13_gram9_checked : box26397_13_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram9_run (by decide +kernel)

private def box26397_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram8_right.bind (run row26397Orientation.signs 32 0x74a9a4b8b476a784764274a9a4b884b7b487b476b7a8ba97b9a5a7939532b960b7a8ba97b9a573643264a793b0439532b061b960b4606340614073645293b083ba73807390426042b38763943294967492747364607276427042))).map Grid.toRows)
private def box26397_13_gram10_run0 : Option (Grid 12) := box26397_13_gram10_run0Rows.map Grid.ofRows
private theorem box26397_13_gram10_run0_eq : (box26397_13_gram8_right.bind (run row26397Orientation.signs 32 0x74a9a4b8b476a784764274a9a4b884b7b487b476b7a8ba97b9a5a7939532b960b7a8ba97b9a573643264a793b0439532b061b960b4606340614073645293b083ba73807390426042b38763943294967492747364607276427042)) = box26397_13_gram10_run0 := by decide +kernel

private def box26397_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram10_run0.bind (run row26397Orientation.signs 13 0x74a9a4b8b476a784764274a9a4b884b7b487b476b7a8ba97b9a5))).map Grid.toRows)
private def box26397_13_gram10_run32 : Option (Grid 12) := box26397_13_gram10_run32Rows.map Grid.ofRows
private theorem box26397_13_gram10_run32_eq : (box26397_13_gram10_run0.bind (run row26397Orientation.signs 13 0x74a9a4b8b476a784764274a9a4b884b7b487b476b7a8ba97b9a5)) = box26397_13_gram10_run32 := by decide +kernel

private theorem box26397_13_gram10_run : box26397_13_gram8_right.bind (run row26397Orientation.signs 45 0x74a9a4b8b476a784764274a9a4b884b7b487b476b7a8ba97b9a5a7939532b960b7a8ba97b9a573643264a793b0439532b061b960b4606340614073645293b083ba73807390426042b38763943294967492747364607276427042) = box26397_13_gram10_run32 :=
  run_from_eq row26397Orientation.signs 32 13 0x74a9a4b8b476a784764274a9a4b884b7b487b476b7a8ba97b9a5a7939532b960b7a8ba97b9a573643264a793b0439532b061b960b4606340614073645293b083ba73807390426042b38763943294967492747364607276427042 box26397_13_gram10_run0_eq (box26397_13_gram10_run32_eq)

def box26397_13_gram10 : Tree 12 := .close 45 0x74a9a4b8b476a784764274a9a4b884b7b487b476b7a8ba97b9a5a7939532b960b7a8ba97b9a573643264a793b0439532b061b960b4606340614073645293b083ba73807390426042b38763943294967492747364607276427042
private theorem box26397_13_gram10_checked : box26397_13_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram10_run (by decide +kernel)

def box26397_13_gram8 : Tree 12 := .split 23 0xb043b4717132b387b165719470947184b9647364529390429132b471847163406394719460949674927471647642 2 4 (-121468412159136) box26397_13_gram9 box26397_13_gram10
private theorem box26397_13_gram8_checked : box26397_13_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram8_run box26397_13_gram8_left_eq box26397_13_gram8_right_eq box26397_13_gram9_checked box26397_13_gram10_checked

def box26397_13_gram6 : Tree 12 := .split 5 0x91326394967492747642 4 7 (-140980850685607) box26397_13_gram7 box26397_13_gram8
private theorem box26397_13_gram6_checked : box26397_13_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram6_run box26397_13_gram6_left_eq box26397_13_gram6_right_eq box26397_13_gram7_checked box26397_13_gram8_checked

def box26397_13_gram4 : Tree 12 := .split 0 0x0 2 4 (-137337993850792) box26397_13_gram5 box26397_13_gram6
private theorem box26397_13_gram4_checked : box26397_13_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram4_run box26397_13_gram4_left_eq box26397_13_gram4_right_eq box26397_13_gram5_checked box26397_13_gram6_checked

def box26397_13_gram2 : Tree 12 := .split 2 0x32402140 4 7 (-163640562402262) box26397_13_gram3 box26397_13_gram4
private theorem box26397_13_gram2_checked : box26397_13_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram2_run box26397_13_gram2_left_eq box26397_13_gram2_right_eq box26397_13_gram3_checked box26397_13_gram4_checked

private theorem box26397_13_gram11_run : box26397_13_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram1_right

private def box26397_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram1_right 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box26397_13_gram11_left : Option (Grid 12) := box26397_13_gram11_leftRows.map Grid.ofRows
private theorem box26397_13_gram11_left_eq : splitChild? row26397Orientation.signs box26397_13_gram1_right 0 0 4 7 (-163640562402262) false = box26397_13_gram11_left := by decide +kernel

private def box26397_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram1_right 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box26397_13_gram11_right : Option (Grid 12) := box26397_13_gram11_rightRows.map Grid.ofRows
private theorem box26397_13_gram11_right_eq : splitChild? row26397Orientation.signs box26397_13_gram1_right 0 0 4 7 (-163640562402262) true = box26397_13_gram11_right := by decide +kernel

private def box26397_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram11_left.bind (run row26397Orientation.signs 3 0x73a97394a784))).map Grid.toRows)
private def box26397_13_gram12_run0 : Option (Grid 12) := box26397_13_gram12_run0Rows.map Grid.ofRows
private theorem box26397_13_gram12_run0_eq : (box26397_13_gram11_left.bind (run row26397Orientation.signs 3 0x73a97394a784)) = box26397_13_gram12_run0 := by decide +kernel

private theorem box26397_13_gram12_run : box26397_13_gram11_left.bind (run row26397Orientation.signs 3 0x73a97394a784) = box26397_13_gram12_run0 :=
  box26397_13_gram12_run0_eq

def box26397_13_gram12 : Tree 12 := .close 3 0x73a97394a784
private theorem box26397_13_gram12_checked : box26397_13_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram12_run (by decide +kernel)

private theorem box26397_13_gram13_run : box26397_13_gram11_right.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram11_right :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram11_right

private def box26397_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram11_right 0 0 2 4 (-66640561284904) false).map Grid.toRows)
private def box26397_13_gram13_left : Option (Grid 12) := box26397_13_gram13_leftRows.map Grid.ofRows
private theorem box26397_13_gram13_left_eq : splitChild? row26397Orientation.signs box26397_13_gram11_right 0 0 2 4 (-66640561284904) false = box26397_13_gram13_left := by decide +kernel

private def box26397_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram11_right 0 0 2 4 (-66640561284904) true).map Grid.toRows)
private def box26397_13_gram13_right : Option (Grid 12) := box26397_13_gram13_rightRows.map Grid.ofRows
private theorem box26397_13_gram13_right_eq : splitChild? row26397Orientation.signs box26397_13_gram11_right 0 0 2 4 (-66640561284904) true = box26397_13_gram13_right := by decide +kernel

private theorem box26397_13_gram14_run : box26397_13_gram13_left.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram13_left :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram13_left

private def box26397_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram13_left 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box26397_13_gram14_left : Option (Grid 12) := box26397_13_gram14_leftRows.map Grid.ofRows
private theorem box26397_13_gram14_left_eq : splitChild? row26397Orientation.signs box26397_13_gram13_left 0 0 4 7 (-140980850685607) false = box26397_13_gram14_left := by decide +kernel

private def box26397_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram13_left 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box26397_13_gram14_right : Option (Grid 12) := box26397_13_gram14_rightRows.map Grid.ofRows
private theorem box26397_13_gram14_right_eq : splitChild? row26397Orientation.signs box26397_13_gram13_left 0 0 4 7 (-140980850685607) true = box26397_13_gram14_right := by decide +kernel

private def box26397_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram14_left.bind (run row26397Orientation.signs 32 0x74a9a4b884b7b487b460b7a8ba736072b041b7a876a8b4a8a4978475857475a3a793b083ba738073703273643264b471634060727042a6b871947094758471849164ba738472904275a954a98697a497b487b38773946394a784967492747642))).map Grid.toRows)
private def box26397_13_gram15_run0 : Option (Grid 12) := box26397_13_gram15_run0Rows.map Grid.ofRows
private theorem box26397_13_gram15_run0_eq : (box26397_13_gram14_left.bind (run row26397Orientation.signs 32 0x74a9a4b884b7b487b460b7a8ba736072b041b7a876a8b4a8a4978475857475a3a793b083ba738073703273643264b471634060727042a6b871947094758471849164ba738472904275a954a98697a497b487b38773946394a784967492747642)) = box26397_13_gram15_run0 := by decide +kernel

private def box26397_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram15_run0.bind (run row26397Orientation.signs 16 0x74a9a4b884b7b487b460b7a8ba736072b041b7a876a8b4a8a4978475857475a3))).map Grid.toRows)
private def box26397_13_gram15_run32 : Option (Grid 12) := box26397_13_gram15_run32Rows.map Grid.ofRows
private theorem box26397_13_gram15_run32_eq : (box26397_13_gram15_run0.bind (run row26397Orientation.signs 16 0x74a9a4b884b7b487b460b7a8ba736072b041b7a876a8b4a8a4978475857475a3)) = box26397_13_gram15_run32 := by decide +kernel

private theorem box26397_13_gram15_run : box26397_13_gram14_left.bind (run row26397Orientation.signs 48 0x74a9a4b884b7b487b460b7a8ba736072b041b7a876a8b4a8a4978475857475a3a793b083ba738073703273643264b471634060727042a6b871947094758471849164ba738472904275a954a98697a497b487b38773946394a784967492747642) = box26397_13_gram15_run32 :=
  run_from_eq row26397Orientation.signs 32 16 0x74a9a4b884b7b487b460b7a8ba736072b041b7a876a8b4a8a4978475857475a3a793b083ba738073703273643264b471634060727042a6b871947094758471849164ba738472904275a954a98697a497b487b38773946394a784967492747642 box26397_13_gram15_run0_eq (box26397_13_gram15_run32_eq)

def box26397_13_gram15 : Tree 12 := .close 48 0x74a9a4b884b7b487b460b7a8ba736072b041b7a876a8b4a8a4978475857475a3a793b083ba738073703273643264b471634060727042a6b871947094758471849164ba738472904275a954a98697a497b487b38773946394a784967492747642
private theorem box26397_13_gram15_checked : box26397_13_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram15_run (by decide +kernel)

private def box26397_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram14_right.bind (run row26397Orientation.signs 4 0x9164967492747642))).map Grid.toRows)
private def box26397_13_gram16_run0 : Option (Grid 12) := box26397_13_gram16_run0Rows.map Grid.ofRows
private theorem box26397_13_gram16_run0_eq : (box26397_13_gram14_right.bind (run row26397Orientation.signs 4 0x9164967492747642)) = box26397_13_gram16_run0 := by decide +kernel

private theorem box26397_13_gram16_run : box26397_13_gram14_right.bind (run row26397Orientation.signs 4 0x9164967492747642) = box26397_13_gram16_run0 :=
  box26397_13_gram16_run0_eq

private def box26397_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram16_run0 0 0 2 4 (-86119695876192) false).map Grid.toRows)
private def box26397_13_gram16_left : Option (Grid 12) := box26397_13_gram16_leftRows.map Grid.ofRows
private theorem box26397_13_gram16_left_eq : splitChild? row26397Orientation.signs box26397_13_gram16_run0 0 0 2 4 (-86119695876192) false = box26397_13_gram16_left := by decide +kernel

private def box26397_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram16_run0 0 0 2 4 (-86119695876192) true).map Grid.toRows)
private def box26397_13_gram16_right : Option (Grid 12) := box26397_13_gram16_rightRows.map Grid.ofRows
private theorem box26397_13_gram16_right_eq : splitChild? row26397Orientation.signs box26397_13_gram16_run0 0 0 2 4 (-86119695876192) true = box26397_13_gram16_right := by decide +kernel

private def box26397_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram16_left.bind (run row26397Orientation.signs 32 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8a3b8b7a8ba97b497a497b096b9a5b175a784b364b064a793a2938273953275328432b0418231b3215021b960b460964021303210a4b8b7a8ba97b497b9a57364a793b283b08382738073a253953284325432b0618231b960b4606340614021303210ba97b387b9a5b0847364a2935293ba737342604295328432b4718471b261b06190418231b960716063403240614021403210b387b16571942194b0748074736452936072b962904270429132329063943294709496749274764290422140))).map Grid.toRows)
private def box26397_13_gram17_run0 : Option (Grid 12) := box26397_13_gram17_run0Rows.map Grid.ofRows
private theorem box26397_13_gram17_run0_eq : (box26397_13_gram16_left.bind (run row26397Orientation.signs 32 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8a3b8b7a8ba97b497a497b096b9a5b175a784b364b064a793a2938273953275328432b0418231b3215021b960b460964021303210a4b8b7a8ba97b497b9a57364a793b283b08382738073a253953284325432b0618231b960b4606340614021303210ba97b387b9a5b0847364a2935293ba737342604295328432b4718471b261b06190418231b960716063403240614021403210b387b16571942194b0748074736452936072b962904270429132329063943294709496749274764290422140)) = box26397_13_gram17_run0 := by decide +kernel

private def box26397_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram17_run0.bind (run row26397Orientation.signs 32 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8a3b8b7a8ba97b497a497b096b9a5b175a784b364b064a793a2938273953275328432b0418231b3215021b960b460964021303210a4b8b7a8ba97b497b9a57364a793b283b08382738073a253953284325432b0618231b960b4606340614021303210ba97b387b9a5b0847364a2935293ba737342604295328432b4718471b261))).map Grid.toRows)
private def box26397_13_gram17_run32 : Option (Grid 12) := box26397_13_gram17_run32Rows.map Grid.ofRows
private theorem box26397_13_gram17_run32_eq : (box26397_13_gram17_run0.bind (run row26397Orientation.signs 32 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8a3b8b7a8ba97b497a497b096b9a5b175a784b364b064a793a2938273953275328432b0418231b3215021b960b460964021303210a4b8b7a8ba97b497b9a57364a793b283b08382738073a253953284325432b0618231b960b4606340614021303210ba97b387b9a5b0847364a2935293ba737342604295328432b4718471b261)) = box26397_13_gram17_run32 := by decide +kernel

private def box26397_13_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram17_run32.bind (run row26397Orientation.signs 32 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8a3b8b7a8ba97b497a497b096b9a5b175a784b364b064a793a2938273953275328432b0418231b3215021b960b460964021303210a4b8b7a8ba97b497b9a57364))).map Grid.toRows)
private def box26397_13_gram17_run64 : Option (Grid 12) := box26397_13_gram17_run64Rows.map Grid.ofRows
private theorem box26397_13_gram17_run64_eq : (box26397_13_gram17_run32.bind (run row26397Orientation.signs 32 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8a3b8b7a8ba97b497a497b096b9a5b175a784b364b064a793a2938273953275328432b0418231b3215021b960b460964021303210a4b8b7a8ba97b497b9a57364)) = box26397_13_gram17_run64 := by decide +kernel

private def box26397_13_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram17_run64.bind (run row26397Orientation.signs 32 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8))).map Grid.toRows)
private def box26397_13_gram17_run96 : Option (Grid 12) := box26397_13_gram17_run96Rows.map Grid.ofRows
private theorem box26397_13_gram17_run96_eq : (box26397_13_gram17_run64.bind (run row26397Orientation.signs 32 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8)) = box26397_13_gram17_run96 := by decide +kernel

private def box26397_13_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram17_run96.bind (run row26397Orientation.signs 20 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7))).map Grid.toRows)
private def box26397_13_gram17_run128 : Option (Grid 12) := box26397_13_gram17_run128Rows.map Grid.ofRows
private theorem box26397_13_gram17_run128_eq : (box26397_13_gram17_run96.bind (run row26397Orientation.signs 20 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7)) = box26397_13_gram17_run128 := by decide +kernel

private theorem box26397_13_gram17_run : box26397_13_gram16_left.bind (run row26397Orientation.signs 148 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8a3b8b7a8ba97b497a497b096b9a5b175a784b364b064a793a2938273953275328432b0418231b3215021b960b460964021303210a4b8b7a8ba97b497b9a57364a793b283b08382738073a253953284325432b0618231b960b4606340614021303210ba97b387b9a5b0847364a2935293ba737342604295328432b4718471b261b06190418231b960716063403240614021403210b387b16571942194b0748074736452936072b962904270429132329063943294709496749274764290422140) = box26397_13_gram17_run128 :=
  run_from_eq row26397Orientation.signs 32 116 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8a3b8b7a8ba97b497a497b096b9a5b175a784b364b064a793a2938273953275328432b0418231b3215021b960b460964021303210a4b8b7a8ba97b497b9a57364a793b283b08382738073a253953284325432b0618231b960b4606340614021303210ba97b387b9a5b0847364a2935293ba737342604295328432b4718471b261b06190418231b960716063403240614021403210b387b16571942194b0748074736452936072b962904270429132329063943294709496749274764290422140 box26397_13_gram17_run0_eq (run_from_eq row26397Orientation.signs 32 84 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8a3b8b7a8ba97b497a497b096b9a5b175a784b364b064a793a2938273953275328432b0418231b3215021b960b460964021303210a4b8b7a8ba97b497b9a57364a793b283b08382738073a253953284325432b0618231b960b4606340614021303210ba97b387b9a5b0847364a2935293ba737342604295328432b4718471b261 box26397_13_gram17_run32_eq (run_from_eq row26397Orientation.signs 32 52 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8a3b8b7a8ba97b497a497b096b9a5b175a784b364b064a793a2938273953275328432b0418231b3215021b960b460964021303210a4b8b7a8ba97b497b9a57364 box26397_13_gram17_run64_eq (run_from_eq row26397Orientation.signs 32 20 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8 box26397_13_gram17_run96_eq (box26397_13_gram17_run128_eq))))

def box26397_13_gram17 : Tree 12 := .close 148 0xb7a4b794a794b764a764a4627642a2b1a6b0b460ba40a640b14021304210321074a9a4b8a1b7a0b7ba97b497a497b296a1b5b9a5b1a5ba95a794a784b264b064a05495a3a293a04295328432a1327132703250b1b041823196b0b960b460213054103210a6b8a4b8a3b8b7a8ba97b497a497b096b9a5b175a784b364b064a793a2938273953275328432b0418231b3215021b960b460964021303210a4b8b7a8ba97b497b9a57364a793b283b08382738073a253953284325432b0618231b960b4606340614021303210ba97b387b9a5b0847364a2935293ba737342604295328432b4718471b261b06190418231b960716063403240614021403210b387b16571942194b0748074736452936072b962904270429132329063943294709496749274764290422140
private theorem box26397_13_gram17_checked : box26397_13_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram17_run (by decide +kernel)

private def box26397_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram16_right.bind (run row26397Orientation.signs 5 0x21402130324032102194))).map Grid.toRows)
private def box26397_13_gram18_run0 : Option (Grid 12) := box26397_13_gram18_run0Rows.map Grid.ofRows
private theorem box26397_13_gram18_run0_eq : (box26397_13_gram16_right.bind (run row26397Orientation.signs 5 0x21402130324032102194)) = box26397_13_gram18_run0 := by decide +kernel

private theorem box26397_13_gram18_run : box26397_13_gram16_right.bind (run row26397Orientation.signs 5 0x21402130324032102194) = box26397_13_gram18_run0 :=
  box26397_13_gram18_run0_eq

def box26397_13_gram18 : Tree 12 := .close 5 0x21402130324032102194
private theorem box26397_13_gram18_checked : box26397_13_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram18_run (by decide +kernel)

def box26397_13_gram16 : Tree 12 := .split 4 0x9164967492747642 2 4 (-86119695876192) box26397_13_gram17 box26397_13_gram18
private theorem box26397_13_gram16_checked : box26397_13_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram16_run box26397_13_gram16_left_eq box26397_13_gram16_right_eq box26397_13_gram17_checked box26397_13_gram18_checked

def box26397_13_gram14 : Tree 12 := .split 0 0x0 4 7 (-140980850685607) box26397_13_gram15 box26397_13_gram16
private theorem box26397_13_gram14_checked : box26397_13_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram14_run box26397_13_gram14_left_eq box26397_13_gram14_right_eq box26397_13_gram15_checked box26397_13_gram16_checked

private def box26397_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram13_right.bind (run row26397Orientation.signs 5 0x96409042927470627642))).map Grid.toRows)
private def box26397_13_gram19_run0 : Option (Grid 12) := box26397_13_gram19_run0Rows.map Grid.ofRows
private theorem box26397_13_gram19_run0_eq : (box26397_13_gram13_right.bind (run row26397Orientation.signs 5 0x96409042927470627642)) = box26397_13_gram19_run0 := by decide +kernel

private theorem box26397_13_gram19_run : box26397_13_gram13_right.bind (run row26397Orientation.signs 5 0x96409042927470627642) = box26397_13_gram19_run0 :=
  box26397_13_gram19_run0_eq

private def box26397_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram19_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box26397_13_gram19_left : Option (Grid 12) := box26397_13_gram19_leftRows.map Grid.ofRows
private theorem box26397_13_gram19_left_eq : splitChild? row26397Orientation.signs box26397_13_gram19_run0 0 0 4 7 (-140980850685607) false = box26397_13_gram19_left := by decide +kernel

private def box26397_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram19_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box26397_13_gram19_right : Option (Grid 12) := box26397_13_gram19_rightRows.map Grid.ofRows
private theorem box26397_13_gram19_right_eq : splitChild? row26397Orientation.signs box26397_13_gram19_run0 0 0 4 7 (-140980850685607) true = box26397_13_gram19_right := by decide +kernel

private def box26397_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram19_left.bind (run row26397Orientation.signs 6 0x728682408274804384727642))).map Grid.toRows)
private def box26397_13_gram20_run0 : Option (Grid 12) := box26397_13_gram20_run0Rows.map Grid.ofRows
private theorem box26397_13_gram20_run0_eq : (box26397_13_gram19_left.bind (run row26397Orientation.signs 6 0x728682408274804384727642)) = box26397_13_gram20_run0 := by decide +kernel

private theorem box26397_13_gram20_run : box26397_13_gram19_left.bind (run row26397Orientation.signs 6 0x728682408274804384727642) = box26397_13_gram20_run0 :=
  box26397_13_gram20_run0_eq

def box26397_13_gram20 : Tree 12 := .close 6 0x728682408274804384727642
private theorem box26397_13_gram20_checked : box26397_13_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram20_run (by decide +kernel)

private def box26397_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram19_right.bind (run row26397Orientation.signs 9 0x704242707420709490629042609496749274))).map Grid.toRows)
private def box26397_13_gram21_run0 : Option (Grid 12) := box26397_13_gram21_run0Rows.map Grid.ofRows
private theorem box26397_13_gram21_run0_eq : (box26397_13_gram19_right.bind (run row26397Orientation.signs 9 0x704242707420709490629042609496749274)) = box26397_13_gram21_run0 := by decide +kernel

private theorem box26397_13_gram21_run : box26397_13_gram19_right.bind (run row26397Orientation.signs 9 0x704242707420709490629042609496749274) = box26397_13_gram21_run0 :=
  box26397_13_gram21_run0_eq

def box26397_13_gram21 : Tree 12 := .close 9 0x704242707420709490629042609496749274
private theorem box26397_13_gram21_checked : box26397_13_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram21_run (by decide +kernel)

def box26397_13_gram19 : Tree 12 := .split 5 0x96409042927470627642 4 7 (-140980850685607) box26397_13_gram20 box26397_13_gram21
private theorem box26397_13_gram19_checked : box26397_13_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram19_run box26397_13_gram19_left_eq box26397_13_gram19_right_eq box26397_13_gram20_checked box26397_13_gram21_checked

def box26397_13_gram13 : Tree 12 := .split 0 0x0 2 4 (-66640561284904) box26397_13_gram14 box26397_13_gram19
private theorem box26397_13_gram13_checked : box26397_13_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram13_run box26397_13_gram13_left_eq box26397_13_gram13_right_eq box26397_13_gram14_checked box26397_13_gram19_checked

def box26397_13_gram11 : Tree 12 := .split 0 0x0 4 7 (-163640562402262) box26397_13_gram12 box26397_13_gram13
private theorem box26397_13_gram11_checked : box26397_13_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram11_run box26397_13_gram11_left_eq box26397_13_gram11_right_eq box26397_13_gram12_checked box26397_13_gram13_checked

def box26397_13_gram1 : Tree 12 := .split 1 0xa784 2 4 (-105598830467479) box26397_13_gram2 box26397_13_gram11
theorem box26397_13_gram1_checked : box26397_13_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram1_run box26397_13_gram1_left_eq box26397_13_gram1_right_eq box26397_13_gram2_checked box26397_13_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
