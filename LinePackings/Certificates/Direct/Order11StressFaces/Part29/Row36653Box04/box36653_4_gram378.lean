module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

/-! # Gram checks for row 36653 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_4_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram336_right.bind (run row36653Orientation.signs 8 0xa3844083438040515320541040834051438054106083408382308130))).map Grid.toRows)
private def box36653_4_gram378_run0 : Option (Grid 11) := box36653_4_gram378_run0Rows.map Grid.ofRows
private theorem box36653_4_gram378_run0_eq : (box36653_4_gram336_right.bind (run row36653Orientation.signs 8 0xa3844083438040515320541040834051438054106083408382308130)) = box36653_4_gram378_run0 := by decide +kernel

private def box36653_4_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram378_run0.bind (run row36653Orientation.signs 6 0xa38440834380405153205410))).map Grid.toRows)
private def box36653_4_gram378_run8 : Option (Grid 11) := box36653_4_gram378_run8Rows.map Grid.ofRows
private theorem box36653_4_gram378_run8_eq : (box36653_4_gram378_run0.bind (run row36653Orientation.signs 6 0xa38440834380405153205410)) = box36653_4_gram378_run8 := by decide +kernel

private theorem box36653_4_gram378_run : box36653_4_gram336_right.bind (run row36653Orientation.signs 14 0xa3844083438040515320541040834051438054106083408382308130) = box36653_4_gram378_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa3844083438040515320541040834051438054106083408382308130 box36653_4_gram378_run0_eq (box36653_4_gram378_run8_eq)

private def box36653_4_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram378_run8 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram378_left : Option (Grid 11) := box36653_4_gram378_leftRows.map Grid.ofRows
private theorem box36653_4_gram378_left_eq : splitChild? row36653Orientation.signs box36653_4_gram378_run8 0 0 5 8 (-42575925275775) false = box36653_4_gram378_left := by decide +kernel

private def box36653_4_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram378_run8 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram378_right : Option (Grid 11) := box36653_4_gram378_rightRows.map Grid.ofRows
private theorem box36653_4_gram378_right_eq : splitChild? row36653Orientation.signs box36653_4_gram378_run8 0 0 5 8 (-42575925275775) true = box36653_4_gram378_right := by decide +kernel

private def box36653_4_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram378_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_4_gram379_run0 : Option (Grid 11) := box36653_4_gram379_run0Rows.map Grid.ofRows
private theorem box36653_4_gram379_run0_eq : (box36653_4_gram378_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_4_gram379_run0 := by decide +kernel

private theorem box36653_4_gram379_run : box36653_4_gram378_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_4_gram379_run0 :=
  box36653_4_gram379_run0_eq

private def box36653_4_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram379_run0 0 0 0 5 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram379_left : Option (Grid 11) := box36653_4_gram379_leftRows.map Grid.ofRows
private theorem box36653_4_gram379_left_eq : splitChild? row36653Orientation.signs box36653_4_gram379_run0 0 0 0 5 (170735203596235) false = box36653_4_gram379_left := by decide +kernel

private def box36653_4_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram379_run0 0 0 0 5 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram379_right : Option (Grid 11) := box36653_4_gram379_rightRows.map Grid.ofRows
private theorem box36653_4_gram379_right_eq : splitChild? row36653Orientation.signs box36653_4_gram379_run0 0 0 0 5 (170735203596235) true = box36653_4_gram379_right := by decide +kernel

private def box36653_4_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram379_left.bind (run row36653Orientation.signs 8 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063654360525360652053a8a3546543605243805340541053a8a3544083654340514380541053a8a3544051215053405410))).map Grid.toRows)
private def box36653_4_gram380_run0 : Option (Grid 11) := box36653_4_gram380_run0Rows.map Grid.ofRows
private theorem box36653_4_gram380_run0_eq : (box36653_4_gram379_left.bind (run row36653Orientation.signs 8 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063654360525360652053a8a3546543605243805340541053a8a3544083654340514380541053a8a3544051215053405410)) = box36653_4_gram380_run0 := by decide +kernel

private def box36653_4_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram380_run0.bind (run row36653Orientation.signs 8 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063654360525360652053a8a3546543605243805340541053a8a354408365434051))).map Grid.toRows)
private def box36653_4_gram380_run8 : Option (Grid 11) := box36653_4_gram380_run8Rows.map Grid.ofRows
private theorem box36653_4_gram380_run8_eq : (box36653_4_gram380_run0.bind (run row36653Orientation.signs 8 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063654360525360652053a8a3546543605243805340541053a8a354408365434051)) = box36653_4_gram380_run8 := by decide +kernel

private def box36653_4_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram380_run8.bind (run row36653Orientation.signs 8 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063654360525360652053a8a35465436052))).map Grid.toRows)
private def box36653_4_gram380_run16 : Option (Grid 11) := box36653_4_gram380_run16Rows.map Grid.ofRows
private theorem box36653_4_gram380_run16_eq : (box36653_4_gram380_run8.bind (run row36653Orientation.signs 8 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063654360525360652053a8a35465436052)) = box36653_4_gram380_run16 := by decide +kernel

private def box36653_4_gram380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram380_run16.bind (run row36653Orientation.signs 8 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063))).map Grid.toRows)
private def box36653_4_gram380_run24 : Option (Grid 11) := box36653_4_gram380_run24Rows.map Grid.ofRows
private theorem box36653_4_gram380_run24_eq : (box36653_4_gram380_run16.bind (run row36653Orientation.signs 8 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063)) = box36653_4_gram380_run24 := by decide +kernel

private def box36653_4_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram380_run24.bind (run row36653Orientation.signs 8 0x604164314360316061204063614360524051316065206120541043856584))).map Grid.toRows)
private def box36653_4_gram380_run32 : Option (Grid 11) := box36653_4_gram380_run32Rows.map Grid.ofRows
private theorem box36653_4_gram380_run32_eq : (box36653_4_gram380_run24.bind (run row36653Orientation.signs 8 0x604164314360316061204063614360524051316065206120541043856584)) = box36653_4_gram380_run32 := by decide +kernel

private def box36653_4_gram380_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram380_run32.bind (run row36653Orientation.signs 7 0x6041643143603160612040636143))).map Grid.toRows)
private def box36653_4_gram380_run40 : Option (Grid 11) := box36653_4_gram380_run40Rows.map Grid.ofRows
private theorem box36653_4_gram380_run40_eq : (box36653_4_gram380_run32.bind (run row36653Orientation.signs 7 0x6041643143603160612040636143)) = box36653_4_gram380_run40 := by decide +kernel

private theorem box36653_4_gram380_run : box36653_4_gram379_left.bind (run row36653Orientation.signs 47 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063654360525360652053a8a3546543605243805340541053a8a3544083654340514380541053a8a3544051215053405410) = box36653_4_gram380_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063654360525360652053a8a3546543605243805340541053a8a3544083654340514380541053a8a3544051215053405410 box36653_4_gram380_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063654360525360652053a8a3546543605243805340541053a8a354408365434051 box36653_4_gram380_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063654360525360652053a8a35465436052 box36653_4_gram380_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063 box36653_4_gram380_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x604164314360316061204063614360524051316065206120541043856584 box36653_4_gram380_run32_eq (box36653_4_gram380_run40_eq)))))

def box36653_4_gram380 : Tree 11 := .close 47 0x60416431436031606120406361436052405131606520612054104385658461844063605253606430652054104063654360525360652053a8a3546543605243805340541053a8a3544083654340514380541053a8a3544051215053405410
private theorem box36653_4_gram380_checked : box36653_4_gram380.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram379_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram380_run (by decide +kernel)

private def box36653_4_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram379_right.bind (run row36653Orientation.signs 8 0x543154605360436031606140643065204063614360524380316064306520658461844083645360524051438031805340814065206120541053a8a3544083654360524051438053406520541053a8a354605240516580534065205410))).map Grid.toRows)
private def box36653_4_gram381_run0 : Option (Grid 11) := box36653_4_gram381_run0Rows.map Grid.ofRows
private theorem box36653_4_gram381_run0_eq : (box36653_4_gram379_right.bind (run row36653Orientation.signs 8 0x543154605360436031606140643065204063614360524380316064306520658461844083645360524051438031805340814065206120541053a8a3544083654360524051438053406520541053a8a354605240516580534065205410)) = box36653_4_gram381_run0 := by decide +kernel

private def box36653_4_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram381_run0.bind (run row36653Orientation.signs 8 0x543154605360436031606140643065204063614360524380316064306520658461844083645360524051438031805340814065206120541053a8a35440836543605240514380534065205410))).map Grid.toRows)
private def box36653_4_gram381_run8 : Option (Grid 11) := box36653_4_gram381_run8Rows.map Grid.ofRows
private theorem box36653_4_gram381_run8_eq : (box36653_4_gram381_run0.bind (run row36653Orientation.signs 8 0x543154605360436031606140643065204063614360524380316064306520658461844083645360524051438031805340814065206120541053a8a35440836543605240514380534065205410)) = box36653_4_gram381_run8 := by decide +kernel

private def box36653_4_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram381_run8.bind (run row36653Orientation.signs 8 0x543154605360436031606140643065204063614360524380316064306520658461844083645360524051438031805340814065206120541053a8a354))).map Grid.toRows)
private def box36653_4_gram381_run16 : Option (Grid 11) := box36653_4_gram381_run16Rows.map Grid.ofRows
private theorem box36653_4_gram381_run16_eq : (box36653_4_gram381_run8.bind (run row36653Orientation.signs 8 0x543154605360436031606140643065204063614360524380316064306520658461844083645360524051438031805340814065206120541053a8a354)) = box36653_4_gram381_run16 := by decide +kernel

private def box36653_4_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram381_run16.bind (run row36653Orientation.signs 8 0x5431546053604360316061406430652040636143605243803160643065206584618440836453605240514380))).map Grid.toRows)
private def box36653_4_gram381_run24 : Option (Grid 11) := box36653_4_gram381_run24Rows.map Grid.ofRows
private theorem box36653_4_gram381_run24_eq : (box36653_4_gram381_run16.bind (run row36653Orientation.signs 8 0x5431546053604360316061406430652040636143605243803160643065206584618440836453605240514380)) = box36653_4_gram381_run24 := by decide +kernel

private def box36653_4_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram381_run24.bind (run row36653Orientation.signs 8 0x54315460536043603160614064306520406361436052438031606430))).map Grid.toRows)
private def box36653_4_gram381_run32 : Option (Grid 11) := box36653_4_gram381_run32Rows.map Grid.ofRows
private theorem box36653_4_gram381_run32_eq : (box36653_4_gram381_run24.bind (run row36653Orientation.signs 8 0x54315460536043603160614064306520406361436052438031606430)) = box36653_4_gram381_run32 := by decide +kernel

private def box36653_4_gram381_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram381_run32.bind (run row36653Orientation.signs 6 0x543154605360436031606140))).map Grid.toRows)
private def box36653_4_gram381_run40 : Option (Grid 11) := box36653_4_gram381_run40Rows.map Grid.ofRows
private theorem box36653_4_gram381_run40_eq : (box36653_4_gram381_run32.bind (run row36653Orientation.signs 6 0x543154605360436031606140)) = box36653_4_gram381_run40 := by decide +kernel

private theorem box36653_4_gram381_run : box36653_4_gram379_right.bind (run row36653Orientation.signs 46 0x543154605360436031606140643065204063614360524380316064306520658461844083645360524051438031805340814065206120541053a8a3544083654360524051438053406520541053a8a354605240516580534065205410) = box36653_4_gram381_run40 :=
  run_from_eq row36653Orientation.signs 8 38 0x543154605360436031606140643065204063614360524380316064306520658461844083645360524051438031805340814065206120541053a8a3544083654360524051438053406520541053a8a354605240516580534065205410 box36653_4_gram381_run0_eq (run_from_eq row36653Orientation.signs 8 30 0x543154605360436031606140643065204063614360524380316064306520658461844083645360524051438031805340814065206120541053a8a35440836543605240514380534065205410 box36653_4_gram381_run8_eq (run_from_eq row36653Orientation.signs 8 22 0x543154605360436031606140643065204063614360524380316064306520658461844083645360524051438031805340814065206120541053a8a354 box36653_4_gram381_run16_eq (run_from_eq row36653Orientation.signs 8 14 0x5431546053604360316061406430652040636143605243803160643065206584618440836453605240514380 box36653_4_gram381_run24_eq (run_from_eq row36653Orientation.signs 8 6 0x54315460536043603160614064306520406361436052438031606430 box36653_4_gram381_run32_eq (box36653_4_gram381_run40_eq)))))

def box36653_4_gram381 : Tree 11 := .close 46 0x543154605360436031606140643065204063614360524380316064306520658461844083645360524051438031805340814065206120541053a8a3544083654360524051438053406520541053a8a354605240516580534065205410
private theorem box36653_4_gram381_checked : box36653_4_gram381.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram379_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram381_run (by decide +kernel)

def box36653_4_gram379 : Tree 11 := .split 1 0x53a8 0 5 (170735203596235) box36653_4_gram380 box36653_4_gram381
private theorem box36653_4_gram379_checked : box36653_4_gram379.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram378_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram379_run box36653_4_gram379_left_eq box36653_4_gram379_right_eq box36653_4_gram380_checked box36653_4_gram381_checked

private def box36653_4_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram378_right.bind (run row36653Orientation.signs 8 0x50626531316053406520612053a44063614360436052a34031406430438565846184a08440515340814064305410a052405154a853a86582))).map Grid.toRows)
private def box36653_4_gram382_run0 : Option (Grid 11) := box36653_4_gram382_run0Rows.map Grid.ofRows
private theorem box36653_4_gram382_run0_eq : (box36653_4_gram378_right.bind (run row36653Orientation.signs 8 0x50626531316053406520612053a44063614360436052a34031406430438565846184a08440515340814064305410a052405154a853a86582)) = box36653_4_gram382_run0 := by decide +kernel

private def box36653_4_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram382_run0.bind (run row36653Orientation.signs 8 0x50626531316053406520612053a44063614360436052a34031406430438565846184a08440515340))).map Grid.toRows)
private def box36653_4_gram382_run8 : Option (Grid 11) := box36653_4_gram382_run8Rows.map Grid.ofRows
private theorem box36653_4_gram382_run8_eq : (box36653_4_gram382_run0.bind (run row36653Orientation.signs 8 0x50626531316053406520612053a44063614360436052a34031406430438565846184a08440515340)) = box36653_4_gram382_run8 := by decide +kernel

private def box36653_4_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram382_run8.bind (run row36653Orientation.signs 8 0x50626531316053406520612053a44063614360436052a340))).map Grid.toRows)
private def box36653_4_gram382_run16 : Option (Grid 11) := box36653_4_gram382_run16Rows.map Grid.ofRows
private theorem box36653_4_gram382_run16_eq : (box36653_4_gram382_run8.bind (run row36653Orientation.signs 8 0x50626531316053406520612053a44063614360436052a340)) = box36653_4_gram382_run16 := by decide +kernel

private def box36653_4_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram382_run16.bind (run row36653Orientation.signs 4 0x5062653131605340))).map Grid.toRows)
private def box36653_4_gram382_run24 : Option (Grid 11) := box36653_4_gram382_run24Rows.map Grid.ofRows
private theorem box36653_4_gram382_run24_eq : (box36653_4_gram382_run16.bind (run row36653Orientation.signs 4 0x5062653131605340)) = box36653_4_gram382_run24 := by decide +kernel

private theorem box36653_4_gram382_run : box36653_4_gram378_right.bind (run row36653Orientation.signs 28 0x50626531316053406520612053a44063614360436052a34031406430438565846184a08440515340814064305410a052405154a853a86582) = box36653_4_gram382_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x50626531316053406520612053a44063614360436052a34031406430438565846184a08440515340814064305410a052405154a853a86582 box36653_4_gram382_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x50626531316053406520612053a44063614360436052a34031406430438565846184a08440515340 box36653_4_gram382_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x50626531316053406520612053a44063614360436052a340 box36653_4_gram382_run16_eq (box36653_4_gram382_run24_eq)))

def box36653_4_gram382 : Tree 11 := .close 28 0x50626531316053406520612053a44063614360436052a34031406430438565846184a08440515340814064305410a052405154a853a86582
private theorem box36653_4_gram382_checked : box36653_4_gram382.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram378_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram382_run (by decide +kernel)

def box36653_4_gram378 : Tree 11 := .split 14 0xa3844083438040515320541040834051438054106083408382308130 5 8 (-42575925275775) box36653_4_gram379 box36653_4_gram382
theorem box36653_4_gram378_checked : box36653_4_gram378.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram336_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram378_run box36653_4_gram378_left_eq box36653_4_gram378_right_eq box36653_4_gram379_checked box36653_4_gram382_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
