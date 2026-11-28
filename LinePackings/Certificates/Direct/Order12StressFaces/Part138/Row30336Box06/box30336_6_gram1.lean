module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box06.Bounds

/-! # Gram checks for row 30336 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30336_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram0_left.bind (run row30336Orientation.signs 2 0x71b4b374))).map Grid.toRows)
private def box30336_6_gram1_run0 : Option (Grid 12) := box30336_6_gram1_run0Rows.map Grid.ofRows
private theorem box30336_6_gram1_run0_eq : (box30336_6_gram0_left.bind (run row30336Orientation.signs 2 0x71b4b374)) = box30336_6_gram1_run0 := by decide +kernel

private theorem box30336_6_gram1_run : box30336_6_gram0_left.bind (run row30336Orientation.signs 2 0x71b4b374) = box30336_6_gram1_run0 :=
  box30336_6_gram1_run0_eq

private def box30336_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram1_run0 0 0 7 8 (81550258884179) false).map Grid.toRows)
private def box30336_6_gram1_left : Option (Grid 12) := box30336_6_gram1_leftRows.map Grid.ofRows
private theorem box30336_6_gram1_left_eq : splitChild? row30336Orientation.signs box30336_6_gram1_run0 0 0 7 8 (81550258884179) false = box30336_6_gram1_left := by decide +kernel

private def box30336_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram1_run0 0 0 7 8 (81550258884179) true).map Grid.toRows)
private def box30336_6_gram1_right : Option (Grid 12) := box30336_6_gram1_rightRows.map Grid.ofRows
private theorem box30336_6_gram1_right_eq : splitChild? row30336Orientation.signs box30336_6_gram1_run0 0 0 7 8 (81550258884179) true = box30336_6_gram1_right := by decide +kernel

private def box30336_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram1_left.bind (run row30336Orientation.signs 6 0xa6876487a1b487b3ba83b387))).map Grid.toRows)
private def box30336_6_gram2_run0 : Option (Grid 12) := box30336_6_gram2_run0Rows.map Grid.ofRows
private theorem box30336_6_gram2_run0_eq : (box30336_6_gram1_left.bind (run row30336Orientation.signs 6 0xa6876487a1b487b3ba83b387)) = box30336_6_gram2_run0 := by decide +kernel

private theorem box30336_6_gram2_run : box30336_6_gram1_left.bind (run row30336Orientation.signs 6 0xa6876487a1b487b3ba83b387) = box30336_6_gram2_run0 :=
  box30336_6_gram2_run0_eq

private def box30336_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram2_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box30336_6_gram2_left : Option (Grid 12) := box30336_6_gram2_leftRows.map Grid.ofRows
private theorem box30336_6_gram2_left_eq : splitChild? row30336Orientation.signs box30336_6_gram2_run0 0 0 4 7 (-159796477886777) false = box30336_6_gram2_left := by decide +kernel

private def box30336_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram2_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box30336_6_gram2_right : Option (Grid 12) := box30336_6_gram2_rightRows.map Grid.ofRows
private theorem box30336_6_gram2_right_eq : splitChild? row30336Orientation.signs box30336_6_gram2_run0 0 0 4 7 (-159796477886777) true = box30336_6_gram2_right := by decide +kernel

private def box30336_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram2_left.bind (run row30336Orientation.signs 1 0xb374))).map Grid.toRows)
private def box30336_6_gram3_run0 : Option (Grid 12) := box30336_6_gram3_run0Rows.map Grid.ofRows
private theorem box30336_6_gram3_run0_eq : (box30336_6_gram2_left.bind (run row30336Orientation.signs 1 0xb374)) = box30336_6_gram3_run0 := by decide +kernel

private theorem box30336_6_gram3_run : box30336_6_gram2_left.bind (run row30336Orientation.signs 1 0xb374) = box30336_6_gram3_run0 :=
  box30336_6_gram3_run0_eq

def box30336_6_gram3 : Tree 12 := .close 1 0xb374
private theorem box30336_6_gram3_checked : box30336_6_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box30336_6_gram3_run (by decide +kernel)

private def box30336_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram2_right.bind (run row30336Orientation.signs 32 0xa684a683a863645363a25362a632653232a0a3b753b743b754a732a675a4ba94a694a97465a3a063605274b1ba91b971b471a05150212130a3b7a1b731b754a732a6b1a575b471b475a491a471a4ba94a694a97465a374b1ba91b971b4715471a3b753b7a1b7b1a575b491b471b475a491a471a4ba94a694a97474b1ba91b971b471547154a7b1a575b491b475a491a471a4ba94a974a17474b1ba91b971b471547154a775b491b471b491a471a4a974a17474b1b47171a4a19771a4a974))).map Grid.toRows)
private def box30336_6_gram4_run0 : Option (Grid 12) := box30336_6_gram4_run0Rows.map Grid.ofRows
private theorem box30336_6_gram4_run0_eq : (box30336_6_gram2_right.bind (run row30336Orientation.signs 32 0xa684a683a863645363a25362a632653232a0a3b753b743b754a732a675a4ba94a694a97465a3a063605274b1ba91b971b471a05150212130a3b7a1b731b754a732a6b1a575b471b475a491a471a4ba94a694a97465a374b1ba91b971b4715471a3b753b7a1b7b1a575b491b471b475a491a471a4ba94a694a97474b1ba91b971b471547154a7b1a575b491b475a491a471a4ba94a974a17474b1ba91b971b471547154a775b491b471b491a471a4a974a17474b1b47171a4a19771a4a974)) = box30336_6_gram4_run0 := by decide +kernel

private def box30336_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram4_run0.bind (run row30336Orientation.signs 32 0xa684a683a863645363a25362a632653232a0a3b753b743b754a732a675a4ba94a694a97465a3a063605274b1ba91b971b471a05150212130a3b7a1b731b754a732a6b1a575b471b475a491a471a4ba94a694a97465a374b1ba91b971b4715471a3b753b7a1b7b1a575b491b471b475a491a471a4ba94a694a97474b1ba91))).map Grid.toRows)
private def box30336_6_gram4_run32 : Option (Grid 12) := box30336_6_gram4_run32Rows.map Grid.ofRows
private theorem box30336_6_gram4_run32_eq : (box30336_6_gram4_run0.bind (run row30336Orientation.signs 32 0xa684a683a863645363a25362a632653232a0a3b753b743b754a732a675a4ba94a694a97465a3a063605274b1ba91b971b471a05150212130a3b7a1b731b754a732a6b1a575b471b475a491a471a4ba94a694a97465a374b1ba91b971b4715471a3b753b7a1b7b1a575b491b471b475a491a471a4ba94a694a97474b1ba91)) = box30336_6_gram4_run32 := by decide +kernel

private def box30336_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram4_run32.bind (run row30336Orientation.signs 31 0xa684a683a863645363a25362a632653232a0a3b753b743b754a732a675a4ba94a694a97465a3a063605274b1ba91b971b471a05150212130a3b7a1b731b7))).map Grid.toRows)
private def box30336_6_gram4_run64 : Option (Grid 12) := box30336_6_gram4_run64Rows.map Grid.ofRows
private theorem box30336_6_gram4_run64_eq : (box30336_6_gram4_run32.bind (run row30336Orientation.signs 31 0xa684a683a863645363a25362a632653232a0a3b753b743b754a732a675a4ba94a694a97465a3a063605274b1ba91b971b471a05150212130a3b7a1b731b7)) = box30336_6_gram4_run64 := by decide +kernel

private theorem box30336_6_gram4_run : box30336_6_gram2_right.bind (run row30336Orientation.signs 95 0xa684a683a863645363a25362a632653232a0a3b753b743b754a732a675a4ba94a694a97465a3a063605274b1ba91b971b471a05150212130a3b7a1b731b754a732a6b1a575b471b475a491a471a4ba94a694a97465a374b1ba91b971b4715471a3b753b7a1b7b1a575b491b471b475a491a471a4ba94a694a97474b1ba91b971b471547154a7b1a575b491b475a491a471a4ba94a974a17474b1ba91b971b471547154a775b491b471b491a471a4a974a17474b1b47171a4a19771a4a974) = box30336_6_gram4_run64 :=
  run_from_eq row30336Orientation.signs 32 63 0xa684a683a863645363a25362a632653232a0a3b753b743b754a732a675a4ba94a694a97465a3a063605274b1ba91b971b471a05150212130a3b7a1b731b754a732a6b1a575b471b475a491a471a4ba94a694a97465a374b1ba91b971b4715471a3b753b7a1b7b1a575b491b471b475a491a471a4ba94a694a97474b1ba91b971b471547154a7b1a575b491b475a491a471a4ba94a974a17474b1ba91b971b471547154a775b491b471b491a471a4a974a17474b1b47171a4a19771a4a974 box30336_6_gram4_run0_eq (run_from_eq row30336Orientation.signs 32 31 0xa684a683a863645363a25362a632653232a0a3b753b743b754a732a675a4ba94a694a97465a3a063605274b1ba91b971b471a05150212130a3b7a1b731b754a732a6b1a575b471b475a491a471a4ba94a694a97465a374b1ba91b971b4715471a3b753b7a1b7b1a575b491b471b475a491a471a4ba94a694a97474b1ba91 box30336_6_gram4_run32_eq (box30336_6_gram4_run64_eq))

def box30336_6_gram4 : Tree 12 := .close 95 0xa684a683a863645363a25362a632653232a0a3b753b743b754a732a675a4ba94a694a97465a3a063605274b1ba91b971b471a05150212130a3b7a1b731b754a732a6b1a575b471b475a491a471a4ba94a694a97465a374b1ba91b971b4715471a3b753b7a1b7b1a575b491b471b475a491a471a4ba94a694a97474b1ba91b971b471547154a7b1a575b491b475a491a471a4ba94a974a17474b1ba91b971b471547154a775b491b471b491a471a4a974a17474b1b47171a4a19771a4a974
private theorem box30336_6_gram4_checked : box30336_6_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box30336_6_gram4_run (by decide +kernel)

def box30336_6_gram2 : Tree 12 := .split 6 0xa6876487a1b487b3ba83b387 4 7 (-159796477886777) box30336_6_gram3 box30336_6_gram4
private theorem box30336_6_gram2_checked : box30336_6_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30336_6_gram2_run box30336_6_gram2_left_eq box30336_6_gram2_right_eq box30336_6_gram3_checked box30336_6_gram4_checked

private def box30336_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram1_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_6_gram5_run0 : Option (Grid 12) := box30336_6_gram5_run0Rows.map Grid.ofRows
private theorem box30336_6_gram5_run0_eq : (box30336_6_gram1_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_6_gram5_run0 := by decide +kernel

private theorem box30336_6_gram5_run : box30336_6_gram1_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_6_gram5_run0 :=
  box30336_6_gram5_run0_eq

private def box30336_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram5_run0 0 0 4 7 (-148180581019926) false).map Grid.toRows)
private def box30336_6_gram5_left : Option (Grid 12) := box30336_6_gram5_leftRows.map Grid.ofRows
private theorem box30336_6_gram5_left_eq : splitChild? row30336Orientation.signs box30336_6_gram5_run0 0 0 4 7 (-148180581019926) false = box30336_6_gram5_left := by decide +kernel

private def box30336_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_6_gram5_run0 0 0 4 7 (-148180581019926) true).map Grid.toRows)
private def box30336_6_gram5_right : Option (Grid 12) := box30336_6_gram5_rightRows.map Grid.ofRows
private theorem box30336_6_gram5_right_eq : splitChild? row30336Orientation.signs box30336_6_gram5_run0 0 0 4 7 (-148180581019926) true = box30336_6_gram5_right := by decide +kernel

private def box30336_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram5_left.bind (run row30336Orientation.signs 1 0x8074))).map Grid.toRows)
private def box30336_6_gram6_run0 : Option (Grid 12) := box30336_6_gram6_run0Rows.map Grid.ofRows
private theorem box30336_6_gram6_run0_eq : (box30336_6_gram5_left.bind (run row30336Orientation.signs 1 0x8074)) = box30336_6_gram6_run0 := by decide +kernel

private theorem box30336_6_gram6_run : box30336_6_gram5_left.bind (run row30336Orientation.signs 1 0x8074) = box30336_6_gram6_run0 :=
  box30336_6_gram6_run0_eq

def box30336_6_gram6 : Tree 12 := .close 1 0x8074
private theorem box30336_6_gram6_checked : box30336_6_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box30336_6_gram6_run (by decide +kernel)

private def box30336_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram5_right.bind (run row30336Orientation.signs 32 0x432121303120321043b731b732a62196b1a591a471a4ba94a6946184a974817474b1ba91b971b471a3b74296b1a591a471a4a174ba9192a8a19782a671a4ba94a694a194a9749874))).map Grid.toRows)
private def box30336_6_gram7_run0 : Option (Grid 12) := box30336_6_gram7_run0Rows.map Grid.ofRows
private theorem box30336_6_gram7_run0_eq : (box30336_6_gram5_right.bind (run row30336Orientation.signs 32 0x432121303120321043b731b732a62196b1a591a471a4ba94a6946184a974817474b1ba91b971b471a3b74296b1a591a471a4a174ba9192a8a19782a671a4ba94a694a194a9749874)) = box30336_6_gram7_run0 := by decide +kernel

private def box30336_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_6_gram7_run0.bind (run row30336Orientation.signs 4 0x4321213031203210))).map Grid.toRows)
private def box30336_6_gram7_run32 : Option (Grid 12) := box30336_6_gram7_run32Rows.map Grid.ofRows
private theorem box30336_6_gram7_run32_eq : (box30336_6_gram7_run0.bind (run row30336Orientation.signs 4 0x4321213031203210)) = box30336_6_gram7_run32 := by decide +kernel

private theorem box30336_6_gram7_run : box30336_6_gram5_right.bind (run row30336Orientation.signs 36 0x432121303120321043b731b732a62196b1a591a471a4ba94a6946184a974817474b1ba91b971b471a3b74296b1a591a471a4a174ba9192a8a19782a671a4ba94a694a194a9749874) = box30336_6_gram7_run32 :=
  run_from_eq row30336Orientation.signs 32 4 0x432121303120321043b731b732a62196b1a591a471a4ba94a6946184a974817474b1ba91b971b471a3b74296b1a591a471a4a174ba9192a8a19782a671a4ba94a694a194a9749874 box30336_6_gram7_run0_eq (box30336_6_gram7_run32_eq)

def box30336_6_gram7 : Tree 12 := .close 36 0x432121303120321043b731b732a62196b1a591a471a4ba94a6946184a974817474b1ba91b971b471a3b74296b1a591a471a4a174ba9192a8a19782a671a4ba94a694a194a9749874
private theorem box30336_6_gram7_checked : box30336_6_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box30336_6_gram7_run (by decide +kernel)

def box30336_6_gram5 : Tree 12 := .split 1 0x6487 4 7 (-148180581019926) box30336_6_gram6 box30336_6_gram7
private theorem box30336_6_gram5_checked : box30336_6_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30336_6_gram5_run box30336_6_gram5_left_eq box30336_6_gram5_right_eq box30336_6_gram6_checked box30336_6_gram7_checked

def box30336_6_gram1 : Tree 12 := .split 2 0x71b4b374 7 8 (81550258884179) box30336_6_gram2 box30336_6_gram5
theorem box30336_6_gram1_checked : box30336_6_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_6_gram1_run box30336_6_gram1_left_eq box30336_6_gram1_right_eq box30336_6_gram2_checked box30336_6_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
