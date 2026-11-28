module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

/-! # Gram checks for row 36653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_6_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram398_right.bind (run row36653Orientation.signs 8 0x438040834051438054104083405143805410408340516083))).map Grid.toRows)
private def box36653_6_gram448_run0 : Option (Grid 11) := box36653_6_gram448_run0Rows.map Grid.ofRows
private theorem box36653_6_gram448_run0_eq : (box36653_6_gram398_right.bind (run row36653Orientation.signs 8 0x438040834051438054104083405143805410408340516083)) = box36653_6_gram448_run0 := by decide +kernel

private def box36653_6_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram448_run0.bind (run row36653Orientation.signs 4 0x4380408340514380))).map Grid.toRows)
private def box36653_6_gram448_run8 : Option (Grid 11) := box36653_6_gram448_run8Rows.map Grid.ofRows
private theorem box36653_6_gram448_run8_eq : (box36653_6_gram448_run0.bind (run row36653Orientation.signs 4 0x4380408340514380)) = box36653_6_gram448_run8 := by decide +kernel

private theorem box36653_6_gram448_run : box36653_6_gram398_right.bind (run row36653Orientation.signs 12 0x438040834051438054104083405143805410408340516083) = box36653_6_gram448_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x438040834051438054104083405143805410408340516083 box36653_6_gram448_run0_eq (box36653_6_gram448_run8_eq)

private def box36653_6_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram448_run8 0 0 5 8 (-44590193718658) false).map Grid.toRows)
private def box36653_6_gram448_left : Option (Grid 11) := box36653_6_gram448_leftRows.map Grid.ofRows
private theorem box36653_6_gram448_left_eq : splitChild? row36653Orientation.signs box36653_6_gram448_run8 0 0 5 8 (-44590193718658) false = box36653_6_gram448_left := by decide +kernel

private def box36653_6_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram448_run8 0 0 5 8 (-44590193718658) true).map Grid.toRows)
private def box36653_6_gram448_right : Option (Grid 11) := box36653_6_gram448_rightRows.map Grid.ofRows
private theorem box36653_6_gram448_right_eq : splitChild? row36653Orientation.signs box36653_6_gram448_run8 0 0 5 8 (-44590193718658) true = box36653_6_gram448_right := by decide +kernel

private theorem box36653_6_gram449_run : box36653_6_gram448_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram448_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram448_left

private def box36653_6_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram448_left 0 0 0 5 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram449_left : Option (Grid 11) := box36653_6_gram449_leftRows.map Grid.ofRows
private theorem box36653_6_gram449_left_eq : splitChild? row36653Orientation.signs box36653_6_gram448_left 0 0 0 5 (171787356780042) false = box36653_6_gram449_left := by decide +kernel

private def box36653_6_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram448_left 0 0 0 5 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram449_right : Option (Grid 11) := box36653_6_gram449_rightRows.map Grid.ofRows
private theorem box36653_6_gram449_right_eq : splitChild? row36653Orientation.signs box36653_6_gram448_left 0 0 0 5 (171787356780042) true = box36653_6_gram449_right := by decide +kernel

private def box36653_6_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram449_left.bind (run row36653Orientation.signs 8 0x53a8a384534054104051652053205410))).map Grid.toRows)
private def box36653_6_gram450_run0 : Option (Grid 11) := box36653_6_gram450_run0Rows.map Grid.ofRows
private theorem box36653_6_gram450_run0_eq : (box36653_6_gram449_left.bind (run row36653Orientation.signs 8 0x53a8a384534054104051652053205410)) = box36653_6_gram450_run0 := by decide +kernel

private theorem box36653_6_gram450_run : box36653_6_gram449_left.bind (run row36653Orientation.signs 8 0x53a8a384534054104051652053205410) = box36653_6_gram450_run0 :=
  box36653_6_gram450_run0_eq

private def box36653_6_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram450_run0 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram450_left : Option (Grid 11) := box36653_6_gram450_leftRows.map Grid.ofRows
private theorem box36653_6_gram450_left_eq : splitChild? row36653Orientation.signs box36653_6_gram450_run0 0 0 0 8 (171787356780042) false = box36653_6_gram450_left := by decide +kernel

private def box36653_6_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram450_run0 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram450_right : Option (Grid 11) := box36653_6_gram450_rightRows.map Grid.ofRows
private theorem box36653_6_gram450_right_eq : splitChild? row36653Orientation.signs box36653_6_gram450_run0 0 0 0 8 (171787356780042) true = box36653_6_gram450_right := by decide +kernel

private def box36653_6_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram450_left.bind (run row36653Orientation.signs 8 0x5460652054104086406364536052405165205410406365436052405143805340541053a8a354408365434380))).map Grid.toRows)
private def box36653_6_gram451_run0 : Option (Grid 11) := box36653_6_gram451_run0Rows.map Grid.ofRows
private theorem box36653_6_gram451_run0_eq : (box36653_6_gram450_left.bind (run row36653Orientation.signs 8 0x5460652054104086406364536052405165205410406365436052405143805340541053a8a354408365434380)) = box36653_6_gram451_run0 := by decide +kernel

private def box36653_6_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram451_run0.bind (run row36653Orientation.signs 8 0x54606520541040864063645360524051652054104063654360524051))).map Grid.toRows)
private def box36653_6_gram451_run8 : Option (Grid 11) := box36653_6_gram451_run8Rows.map Grid.ofRows
private theorem box36653_6_gram451_run8_eq : (box36653_6_gram451_run0.bind (run row36653Orientation.signs 8 0x54606520541040864063645360524051652054104063654360524051)) = box36653_6_gram451_run8 := by decide +kernel

private def box36653_6_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram451_run8.bind (run row36653Orientation.signs 6 0x546065205410408640636453))).map Grid.toRows)
private def box36653_6_gram451_run16 : Option (Grid 11) := box36653_6_gram451_run16Rows.map Grid.ofRows
private theorem box36653_6_gram451_run16_eq : (box36653_6_gram451_run8.bind (run row36653Orientation.signs 6 0x546065205410408640636453)) = box36653_6_gram451_run16 := by decide +kernel

private theorem box36653_6_gram451_run : box36653_6_gram450_left.bind (run row36653Orientation.signs 22 0x5460652054104086406364536052405165205410406365436052405143805340541053a8a354408365434380) = box36653_6_gram451_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x5460652054104086406364536052405165205410406365436052405143805340541053a8a354408365434380 box36653_6_gram451_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x54606520541040864063645360524051652054104063654360524051 box36653_6_gram451_run8_eq (box36653_6_gram451_run16_eq))

def box36653_6_gram451 : Tree 11 := .close 22 0x5460652054104086406364536052405165205410406365436052405143805340541053a8a354408365434380
private theorem box36653_6_gram451_checked : box36653_6_gram451.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram450_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram451_run (by decide +kernel)

private def box36653_6_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram450_right.bind (run row36653Orientation.signs 8 0x5431436031606120546361436052405131805360436064306520541053a86184a354648340836052658043808130))).map Grid.toRows)
private def box36653_6_gram452_run0 : Option (Grid 11) := box36653_6_gram452_run0Rows.map Grid.ofRows
private theorem box36653_6_gram452_run0_eq : (box36653_6_gram450_right.bind (run row36653Orientation.signs 8 0x5431436031606120546361436052405131805360436064306520541053a86184a354648340836052658043808130)) = box36653_6_gram452_run0 := by decide +kernel

private def box36653_6_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram452_run0.bind (run row36653Orientation.signs 8 0x5431436031606120546361436052405131805360436064306520541053a8))).map Grid.toRows)
private def box36653_6_gram452_run8 : Option (Grid 11) := box36653_6_gram452_run8Rows.map Grid.ofRows
private theorem box36653_6_gram452_run8_eq : (box36653_6_gram452_run0.bind (run row36653Orientation.signs 8 0x5431436031606120546361436052405131805360436064306520541053a8)) = box36653_6_gram452_run8 := by decide +kernel

private def box36653_6_gram452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram452_run8.bind (run row36653Orientation.signs 7 0x5431436031606120546361436052))).map Grid.toRows)
private def box36653_6_gram452_run16 : Option (Grid 11) := box36653_6_gram452_run16Rows.map Grid.ofRows
private theorem box36653_6_gram452_run16_eq : (box36653_6_gram452_run8.bind (run row36653Orientation.signs 7 0x5431436031606120546361436052)) = box36653_6_gram452_run16 := by decide +kernel

private theorem box36653_6_gram452_run : box36653_6_gram450_right.bind (run row36653Orientation.signs 23 0x5431436031606120546361436052405131805360436064306520541053a86184a354648340836052658043808130) = box36653_6_gram452_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x5431436031606120546361436052405131805360436064306520541053a86184a354648340836052658043808130 box36653_6_gram452_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x5431436031606120546361436052405131805360436064306520541053a8 box36653_6_gram452_run8_eq (box36653_6_gram452_run16_eq))

def box36653_6_gram452 : Tree 11 := .close 23 0x5431436031606120546361436052405131805360436064306520541053a86184a354648340836052658043808130
private theorem box36653_6_gram452_checked : box36653_6_gram452.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram450_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram452_run (by decide +kernel)

def box36653_6_gram450 : Tree 11 := .split 8 0x53a8a384534054104051652053205410 0 8 (171787356780042) box36653_6_gram451 box36653_6_gram452
private theorem box36653_6_gram450_checked : box36653_6_gram450.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram449_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram450_run box36653_6_gram450_left_eq box36653_6_gram450_right_eq box36653_6_gram451_checked box36653_6_gram452_checked

private def box36653_6_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram449_right.bind (run row36653Orientation.signs 8 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083654360524051438053606520541053a84083605240514380a34065205410a084a0546052405165805340652053205410))).map Grid.toRows)
private def box36653_6_gram453_run0 : Option (Grid 11) := box36653_6_gram453_run0Rows.map Grid.ofRows
private theorem box36653_6_gram453_run0_eq : (box36653_6_gram449_right.bind (run row36653Orientation.signs 8 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083654360524051438053606520541053a84083605240514380a34065205410a084a0546052405165805340652053205410)) = box36653_6_gram453_run0 := by decide +kernel

private def box36653_6_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram453_run0.bind (run row36653Orientation.signs 8 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083654360524051438053606520541053a84083605240514380a34065205410a084))).map Grid.toRows)
private def box36653_6_gram453_run8 : Option (Grid 11) := box36653_6_gram453_run8Rows.map Grid.ofRows
private theorem box36653_6_gram453_run8_eq : (box36653_6_gram453_run0.bind (run row36653Orientation.signs 8 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083654360524051438053606520541053a84083605240514380a34065205410a084)) = box36653_6_gram453_run8 := by decide +kernel

private def box36653_6_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram453_run8.bind (run row36653Orientation.signs 8 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083654360524051438053606520541053a8))).map Grid.toRows)
private def box36653_6_gram453_run16 : Option (Grid 11) := box36653_6_gram453_run16Rows.map Grid.ofRows
private theorem box36653_6_gram453_run16_eq : (box36653_6_gram453_run8.bind (run row36653Orientation.signs 8 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083654360524051438053606520541053a8)) = box36653_6_gram453_run16 := by decide +kernel

private def box36653_6_gram453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram453_run16.bind (run row36653Orientation.signs 8 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083))).map Grid.toRows)
private def box36653_6_gram453_run24 : Option (Grid 11) := box36653_6_gram453_run24Rows.map Grid.ofRows
private theorem box36653_6_gram453_run24_eq : (box36653_6_gram453_run16.bind (run row36653Orientation.signs 8 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083)) = box36653_6_gram453_run24 := by decide +kernel

private def box36653_6_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram453_run24.bind (run row36653Orientation.signs 8 0x40656584546340636453604360524051504143805360652054105486648565844063645360524380652054106584408364536543))).map Grid.toRows)
private def box36653_6_gram453_run32 : Option (Grid 11) := box36653_6_gram453_run32Rows.map Grid.ofRows
private theorem box36653_6_gram453_run32_eq : (box36653_6_gram453_run24.bind (run row36653Orientation.signs 8 0x40656584546340636453604360524051504143805360652054105486648565844063645360524380652054106584408364536543)) = box36653_6_gram453_run32 := by decide +kernel

private def box36653_6_gram453_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram453_run32.bind (run row36653Orientation.signs 8 0x406565845463406364536043605240515041438053606520541054866485658440636453))).map Grid.toRows)
private def box36653_6_gram453_run40 : Option (Grid 11) := box36653_6_gram453_run40Rows.map Grid.ofRows
private theorem box36653_6_gram453_run40_eq : (box36653_6_gram453_run32.bind (run row36653Orientation.signs 8 0x406565845463406364536043605240515041438053606520541054866485658440636453)) = box36653_6_gram453_run40 := by decide +kernel

private def box36653_6_gram453_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram453_run40.bind (run row36653Orientation.signs 8 0x4065658454634063645360436052405150414380))).map Grid.toRows)
private def box36653_6_gram453_run48 : Option (Grid 11) := box36653_6_gram453_run48Rows.map Grid.ofRows
private theorem box36653_6_gram453_run48_eq : (box36653_6_gram453_run40.bind (run row36653Orientation.signs 8 0x4065658454634063645360436052405150414380)) = box36653_6_gram453_run48 := by decide +kernel

private def box36653_6_gram453_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram453_run48.bind (run row36653Orientation.signs 2 0x40656584))).map Grid.toRows)
private def box36653_6_gram453_run56 : Option (Grid 11) := box36653_6_gram453_run56Rows.map Grid.ofRows
private theorem box36653_6_gram453_run56_eq : (box36653_6_gram453_run48.bind (run row36653Orientation.signs 2 0x40656584)) = box36653_6_gram453_run56 := by decide +kernel

private theorem box36653_6_gram453_run : box36653_6_gram449_right.bind (run row36653Orientation.signs 58 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083654360524051438053606520541053a84083605240514380a34065205410a084a0546052405165805340652053205410) = box36653_6_gram453_run56 :=
  run_from_eq row36653Orientation.signs 8 50 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083654360524051438053606520541053a84083605240514380a34065205410a084a0546052405165805340652053205410 box36653_6_gram453_run0_eq (run_from_eq row36653Orientation.signs 8 42 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083654360524051438053606520541053a84083605240514380a34065205410a084 box36653_6_gram453_run8_eq (run_from_eq row36653Orientation.signs 8 34 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083654360524051438053606520541053a8 box36653_6_gram453_run16_eq (run_from_eq row36653Orientation.signs 8 26 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083 box36653_6_gram453_run24_eq (run_from_eq row36653Orientation.signs 8 18 0x40656584546340636453604360524051504143805360652054105486648565844063645360524380652054106584408364536543 box36653_6_gram453_run32_eq (run_from_eq row36653Orientation.signs 8 10 0x406565845463406364536043605240515041438053606520541054866485658440636453 box36653_6_gram453_run40_eq (run_from_eq row36653Orientation.signs 8 2 0x4065658454634063645360436052405150414380 box36653_6_gram453_run48_eq (box36653_6_gram453_run56_eq)))))))

def box36653_6_gram453 : Tree 11 := .close 58 0x406565845463406364536043605240515041438053606520541054866485658440636453605243806520541065844083645365436052405143806520541053a8a3544083654360524051438053606520541053a84083605240514380a34065205410a084a0546052405165805340652053205410
private theorem box36653_6_gram453_checked : box36653_6_gram453.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram449_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram453_run (by decide +kernel)

def box36653_6_gram449 : Tree 11 := .split 0 0x0 0 5 (171787356780042) box36653_6_gram450 box36653_6_gram453
private theorem box36653_6_gram449_checked : box36653_6_gram449.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram448_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram449_run box36653_6_gram449_left_eq box36653_6_gram449_right_eq box36653_6_gram450_checked box36653_6_gram453_checked

private def box36653_6_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram448_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_6_gram454_run0 : Option (Grid 11) := box36653_6_gram454_run0Rows.map Grid.ofRows
private theorem box36653_6_gram454_run0_eq : (box36653_6_gram448_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_6_gram454_run0 := by decide +kernel

private theorem box36653_6_gram454_run : box36653_6_gram448_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_6_gram454_run0 :=
  box36653_6_gram454_run0_eq

private def box36653_6_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram454_run0 0 0 0 5 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram454_left : Option (Grid 11) := box36653_6_gram454_leftRows.map Grid.ofRows
private theorem box36653_6_gram454_left_eq : splitChild? row36653Orientation.signs box36653_6_gram454_run0 0 0 0 5 (171787356780042) false = box36653_6_gram454_left := by decide +kernel

private def box36653_6_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram454_run0 0 0 0 5 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram454_right : Option (Grid 11) := box36653_6_gram454_rightRows.map Grid.ofRows
private theorem box36653_6_gram454_right_eq : splitChild? row36653Orientation.signs box36653_6_gram454_run0 0 0 0 5 (171787356780042) true = box36653_6_gram454_right := by decide +kernel

private def box36653_6_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram454_left.bind (run row36653Orientation.signs 8 0x10545463406360524051652054105486438553a46584a3544063605240515360436064306520541065846483406360524051541043856584648340836543658254108210438540512150534053205410))).map Grid.toRows)
private def box36653_6_gram455_run0 : Option (Grid 11) := box36653_6_gram455_run0Rows.map Grid.ofRows
private theorem box36653_6_gram455_run0_eq : (box36653_6_gram454_left.bind (run row36653Orientation.signs 8 0x10545463406360524051652054105486438553a46584a3544063605240515360436064306520541065846483406360524051541043856584648340836543658254108210438540512150534053205410)) = box36653_6_gram455_run0 := by decide +kernel

private def box36653_6_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram455_run0.bind (run row36653Orientation.signs 8 0x10545463406360524051652054105486438553a46584a35440636052405153604360643065205410658464834063605240515410438565846483408365436582))).map Grid.toRows)
private def box36653_6_gram455_run8 : Option (Grid 11) := box36653_6_gram455_run8Rows.map Grid.ofRows
private theorem box36653_6_gram455_run8_eq : (box36653_6_gram455_run0.bind (run row36653Orientation.signs 8 0x10545463406360524051652054105486438553a46584a35440636052405153604360643065205410658464834063605240515410438565846483408365436582)) = box36653_6_gram455_run8 := by decide +kernel

private def box36653_6_gram455_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram455_run8.bind (run row36653Orientation.signs 8 0x10545463406360524051652054105486438553a46584a354406360524051536043606430652054106584648340636052))).map Grid.toRows)
private def box36653_6_gram455_run16 : Option (Grid 11) := box36653_6_gram455_run16Rows.map Grid.ofRows
private theorem box36653_6_gram455_run16_eq : (box36653_6_gram455_run8.bind (run row36653Orientation.signs 8 0x10545463406360524051652054105486438553a46584a354406360524051536043606430652054106584648340636052)) = box36653_6_gram455_run16 := by decide +kernel

private def box36653_6_gram455_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram455_run16.bind (run row36653Orientation.signs 8 0x10545463406360524051652054105486438553a46584a3544063605240515360))).map Grid.toRows)
private def box36653_6_gram455_run24 : Option (Grid 11) := box36653_6_gram455_run24Rows.map Grid.ofRows
private theorem box36653_6_gram455_run24_eq : (box36653_6_gram455_run16.bind (run row36653Orientation.signs 8 0x10545463406360524051652054105486438553a46584a3544063605240515360)) = box36653_6_gram455_run24 := by decide +kernel

private def box36653_6_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram455_run24.bind (run row36653Orientation.signs 8 0x10545463406360524051652054105486))).map Grid.toRows)
private def box36653_6_gram455_run32 : Option (Grid 11) := box36653_6_gram455_run32Rows.map Grid.ofRows
private theorem box36653_6_gram455_run32_eq : (box36653_6_gram455_run24.bind (run row36653Orientation.signs 8 0x10545463406360524051652054105486)) = box36653_6_gram455_run32 := by decide +kernel

private theorem box36653_6_gram455_run : box36653_6_gram454_left.bind (run row36653Orientation.signs 40 0x10545463406360524051652054105486438553a46584a3544063605240515360436064306520541065846483406360524051541043856584648340836543658254108210438540512150534053205410) = box36653_6_gram455_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x10545463406360524051652054105486438553a46584a3544063605240515360436064306520541065846483406360524051541043856584648340836543658254108210438540512150534053205410 box36653_6_gram455_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x10545463406360524051652054105486438553a46584a35440636052405153604360643065205410658464834063605240515410438565846483408365436582 box36653_6_gram455_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x10545463406360524051652054105486438553a46584a354406360524051536043606430652054106584648340636052 box36653_6_gram455_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x10545463406360524051652054105486438553a46584a3544063605240515360 box36653_6_gram455_run24_eq (box36653_6_gram455_run32_eq))))

def box36653_6_gram455 : Tree 11 := .close 40 0x10545463406360524051652054105486438553a46584a3544063605240515360436064306520541065846483406360524051541043856584648340836543658254108210438540512150534053205410
private theorem box36653_6_gram455_checked : box36653_6_gram455.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram454_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram455_run (by decide +kernel)

private def box36653_6_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram454_right.bind (run row36653Orientation.signs 8 0x504154866584643065205410605240516584654364305410438540515340652053205410))).map Grid.toRows)
private def box36653_6_gram456_run0 : Option (Grid 11) := box36653_6_gram456_run0Rows.map Grid.ofRows
private theorem box36653_6_gram456_run0_eq : (box36653_6_gram454_right.bind (run row36653Orientation.signs 8 0x504154866584643065205410605240516584654364305410438540515340652053205410)) = box36653_6_gram456_run0 := by decide +kernel

private def box36653_6_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram456_run0.bind (run row36653Orientation.signs 8 0x5041548665846430652054106052405165846543))).map Grid.toRows)
private def box36653_6_gram456_run8 : Option (Grid 11) := box36653_6_gram456_run8Rows.map Grid.ofRows
private theorem box36653_6_gram456_run8_eq : (box36653_6_gram456_run0.bind (run row36653Orientation.signs 8 0x5041548665846430652054106052405165846543)) = box36653_6_gram456_run8 := by decide +kernel

private def box36653_6_gram456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram456_run8.bind (run row36653Orientation.signs 2 0x50415486))).map Grid.toRows)
private def box36653_6_gram456_run16 : Option (Grid 11) := box36653_6_gram456_run16Rows.map Grid.ofRows
private theorem box36653_6_gram456_run16_eq : (box36653_6_gram456_run8.bind (run row36653Orientation.signs 2 0x50415486)) = box36653_6_gram456_run16 := by decide +kernel

private theorem box36653_6_gram456_run : box36653_6_gram454_right.bind (run row36653Orientation.signs 18 0x504154866584643065205410605240516584654364305410438540515340652053205410) = box36653_6_gram456_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x504154866584643065205410605240516584654364305410438540515340652053205410 box36653_6_gram456_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5041548665846430652054106052405165846543 box36653_6_gram456_run8_eq (box36653_6_gram456_run16_eq))

def box36653_6_gram456 : Tree 11 := .close 18 0x504154866584643065205410605240516584654364305410438540515340652053205410
private theorem box36653_6_gram456_checked : box36653_6_gram456.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram454_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram456_run (by decide +kernel)

def box36653_6_gram454 : Tree 11 := .split 1 0x53a8 0 5 (171787356780042) box36653_6_gram455 box36653_6_gram456
private theorem box36653_6_gram454_checked : box36653_6_gram454.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram448_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram454_run box36653_6_gram454_left_eq box36653_6_gram454_right_eq box36653_6_gram455_checked box36653_6_gram456_checked

def box36653_6_gram448 : Tree 11 := .split 12 0x438040834051438054104083405143805410408340516083 5 8 (-44590193718658) box36653_6_gram449 box36653_6_gram454
theorem box36653_6_gram448_checked : box36653_6_gram448.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram398_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram448_run box36653_6_gram448_left_eq box36653_6_gram448_right_eq box36653_6_gram449_checked box36653_6_gram454_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
