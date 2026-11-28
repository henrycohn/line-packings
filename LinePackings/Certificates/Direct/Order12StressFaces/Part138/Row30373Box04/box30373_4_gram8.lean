module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box04.Bounds

/-! # Gram checks for row 30373 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30373_4_gram8_run : box30373_4_gram0_right.bind (run row30373Orientation.signs 0 0x0) = box30373_4_gram0_right :=
  run_from_zero row30373Orientation.signs 0 box30373_4_gram0_right

private def box30373_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram0_right 0 0 0 5 (104509857287144) false).map Grid.toRows)
private def box30373_4_gram8_left : Option (Grid 12) := box30373_4_gram8_leftRows.map Grid.ofRows
private theorem box30373_4_gram8_left_eq : splitChild? row30373Orientation.signs box30373_4_gram0_right 0 0 0 5 (104509857287144) false = box30373_4_gram8_left := by decide +kernel

private def box30373_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram0_right 0 0 0 5 (104509857287144) true).map Grid.toRows)
private def box30373_4_gram8_right : Option (Grid 12) := box30373_4_gram8_rightRows.map Grid.ofRows
private theorem box30373_4_gram8_right_eq : splitChild? row30373Orientation.signs box30373_4_gram0_right 0 0 0 5 (104509857287144) true = box30373_4_gram8_right := by decide +kernel

private def box30373_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram8_left.bind (run row30373Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box30373_4_gram9_run0 : Option (Grid 12) := box30373_4_gram9_run0Rows.map Grid.ofRows
private theorem box30373_4_gram9_run0_eq : (box30373_4_gram8_left.bind (run row30373Orientation.signs 2 0x92303270)) = box30373_4_gram9_run0 := by decide +kernel

private theorem box30373_4_gram9_run : box30373_4_gram8_left.bind (run row30373Orientation.signs 2 0x92303270) = box30373_4_gram9_run0 :=
  box30373_4_gram9_run0_eq

private def box30373_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram9_run0 0 0 0 9 (162182610179236) false).map Grid.toRows)
private def box30373_4_gram9_left : Option (Grid 12) := box30373_4_gram9_leftRows.map Grid.ofRows
private theorem box30373_4_gram9_left_eq : splitChild? row30373Orientation.signs box30373_4_gram9_run0 0 0 0 9 (162182610179236) false = box30373_4_gram9_left := by decide +kernel

private def box30373_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram9_run0 0 0 0 9 (162182610179236) true).map Grid.toRows)
private def box30373_4_gram9_right : Option (Grid 12) := box30373_4_gram9_rightRows.map Grid.ofRows
private theorem box30373_4_gram9_right_eq : splitChild? row30373Orientation.signs box30373_4_gram9_run0 0 0 0 9 (162182610179236) true = box30373_4_gram9_right := by decide +kernel

private def box30373_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram9_left.bind (run row30373Orientation.signs 1 0xb093))).map Grid.toRows)
private def box30373_4_gram10_run0 : Option (Grid 12) := box30373_4_gram10_run0Rows.map Grid.ofRows
private theorem box30373_4_gram10_run0_eq : (box30373_4_gram9_left.bind (run row30373Orientation.signs 1 0xb093)) = box30373_4_gram10_run0 := by decide +kernel

private theorem box30373_4_gram10_run : box30373_4_gram9_left.bind (run row30373Orientation.signs 1 0xb093) = box30373_4_gram10_run0 :=
  box30373_4_gram10_run0_eq

private def box30373_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram10_run0 0 0 0 5 (61207398607527) false).map Grid.toRows)
private def box30373_4_gram10_left : Option (Grid 12) := box30373_4_gram10_leftRows.map Grid.ofRows
private theorem box30373_4_gram10_left_eq : splitChild? row30373Orientation.signs box30373_4_gram10_run0 0 0 0 5 (61207398607527) false = box30373_4_gram10_left := by decide +kernel

private def box30373_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram10_run0 0 0 0 5 (61207398607527) true).map Grid.toRows)
private def box30373_4_gram10_right : Option (Grid 12) := box30373_4_gram10_rightRows.map Grid.ofRows
private theorem box30373_4_gram10_right_eq : splitChild? row30373Orientation.signs box30373_4_gram10_run0 0 0 0 5 (61207398607527) true = box30373_4_gram10_right := by decide +kernel

private def box30373_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram10_left.bind (run row30373Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box30373_4_gram11_run0 : Option (Grid 12) := box30373_4_gram11_run0Rows.map Grid.ofRows
private theorem box30373_4_gram11_run0_eq : (box30373_4_gram10_left.bind (run row30373Orientation.signs 2 0x20512150)) = box30373_4_gram11_run0 := by decide +kernel

private theorem box30373_4_gram11_run : box30373_4_gram10_left.bind (run row30373Orientation.signs 2 0x20512150) = box30373_4_gram11_run0 :=
  box30373_4_gram11_run0_eq

def box30373_4_gram11 : Tree 12 := .close 2 0x20512150
private theorem box30373_4_gram11_checked : box30373_4_gram11.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box30373_4_gram11_run (by decide +kernel)

private def box30373_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram10_right.bind (run row30373Orientation.signs 14 0x91809172718092b77285807382537053821070859853805321509530))).map Grid.toRows)
private def box30373_4_gram12_run0 : Option (Grid 12) := box30373_4_gram12_run0Rows.map Grid.ofRows
private theorem box30373_4_gram12_run0_eq : (box30373_4_gram10_right.bind (run row30373Orientation.signs 14 0x91809172718092b77285807382537053821070859853805321509530)) = box30373_4_gram12_run0 := by decide +kernel

private theorem box30373_4_gram12_run : box30373_4_gram10_right.bind (run row30373Orientation.signs 14 0x91809172718092b77285807382537053821070859853805321509530) = box30373_4_gram12_run0 :=
  box30373_4_gram12_run0_eq

private def box30373_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram12_run0 0 0 0 9 (140456383932266) false).map Grid.toRows)
private def box30373_4_gram12_left : Option (Grid 12) := box30373_4_gram12_leftRows.map Grid.ofRows
private theorem box30373_4_gram12_left_eq : splitChild? row30373Orientation.signs box30373_4_gram12_run0 0 0 0 9 (140456383932266) false = box30373_4_gram12_left := by decide +kernel

private def box30373_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram12_run0 0 0 0 9 (140456383932266) true).map Grid.toRows)
private def box30373_4_gram12_right : Option (Grid 12) := box30373_4_gram12_rightRows.map Grid.ofRows
private theorem box30373_4_gram12_right_eq : splitChild? row30373Orientation.signs box30373_4_gram12_run0 0 0 0 9 (140456383932266) true = box30373_4_gram12_right := by decide +kernel

private def box30373_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram12_left.bind (run row30373Orientation.signs 12 0x849032109853845395415490439040913190918098709510))).map Grid.toRows)
private def box30373_4_gram13_run0 : Option (Grid 12) := box30373_4_gram13_run0Rows.map Grid.ofRows
private theorem box30373_4_gram13_run0_eq : (box30373_4_gram12_left.bind (run row30373Orientation.signs 12 0x849032109853845395415490439040913190918098709510)) = box30373_4_gram13_run0 := by decide +kernel

private theorem box30373_4_gram13_run : box30373_4_gram12_left.bind (run row30373Orientation.signs 12 0x849032109853845395415490439040913190918098709510) = box30373_4_gram13_run0 :=
  box30373_4_gram13_run0_eq

private def box30373_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram13_run0 0 0 0 5 (82858627947335) false).map Grid.toRows)
private def box30373_4_gram13_left : Option (Grid 12) := box30373_4_gram13_leftRows.map Grid.ofRows
private theorem box30373_4_gram13_left_eq : splitChild? row30373Orientation.signs box30373_4_gram13_run0 0 0 0 5 (82858627947335) false = box30373_4_gram13_left := by decide +kernel

private def box30373_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram13_run0 0 0 0 5 (82858627947335) true).map Grid.toRows)
private def box30373_4_gram13_right : Option (Grid 12) := box30373_4_gram13_rightRows.map Grid.ofRows
private theorem box30373_4_gram13_right_eq : splitChild? row30373Orientation.signs box30373_4_gram13_run0 0 0 0 5 (82858627947335) true = box30373_4_gram13_right := by decide +kernel

private def box30373_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram13_left.bind (run row30373Orientation.signs 7 0x5031315031203190325091502150))).map Grid.toRows)
private def box30373_4_gram14_run0 : Option (Grid 12) := box30373_4_gram14_run0Rows.map Grid.ofRows
private theorem box30373_4_gram14_run0_eq : (box30373_4_gram13_left.bind (run row30373Orientation.signs 7 0x5031315031203190325091502150)) = box30373_4_gram14_run0 := by decide +kernel

private theorem box30373_4_gram14_run : box30373_4_gram13_left.bind (run row30373Orientation.signs 7 0x5031315031203190325091502150) = box30373_4_gram14_run0 :=
  box30373_4_gram14_run0_eq

def box30373_4_gram14 : Tree 12 := .close 7 0x5031315031203190325091502150
private theorem box30373_4_gram14_checked : box30373_4_gram14.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box30373_4_gram14_run (by decide +kernel)

private def box30373_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram13_right.bind (run row30373Orientation.signs 32 0xb2a6a2434392a372ba8142512130321092b7b297b197a2b67285a18497839853825371538490ba80b1808450815031509230951092b7b297b197b097a0849783807398537053a081405154903190925032509150815021509530))).map Grid.toRows)
private def box30373_4_gram15_run0 : Option (Grid 12) := box30373_4_gram15_run0Rows.map Grid.ofRows
private theorem box30373_4_gram15_run0_eq : (box30373_4_gram13_right.bind (run row30373Orientation.signs 32 0xb2a6a2434392a372ba8142512130321092b7b297b197a2b67285a18497839853825371538490ba80b1808450815031509230951092b7b297b197b097a0849783807398537053a081405154903190925032509150815021509530)) = box30373_4_gram15_run0 := by decide +kernel

private def box30373_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram15_run0.bind (run row30373Orientation.signs 13 0xb2a6a2434392a372ba8142512130321092b7b297b197a2b67285))).map Grid.toRows)
private def box30373_4_gram15_run32 : Option (Grid 12) := box30373_4_gram15_run32Rows.map Grid.ofRows
private theorem box30373_4_gram15_run32_eq : (box30373_4_gram15_run0.bind (run row30373Orientation.signs 13 0xb2a6a2434392a372ba8142512130321092b7b297b197a2b67285)) = box30373_4_gram15_run32 := by decide +kernel

private theorem box30373_4_gram15_run : box30373_4_gram13_right.bind (run row30373Orientation.signs 45 0xb2a6a2434392a372ba8142512130321092b7b297b197a2b67285a18497839853825371538490ba80b1808450815031509230951092b7b297b197b097a0849783807398537053a081405154903190925032509150815021509530) = box30373_4_gram15_run32 :=
  run_from_eq row30373Orientation.signs 32 13 0xb2a6a2434392a372ba8142512130321092b7b297b197a2b67285a18497839853825371538490ba80b1808450815031509230951092b7b297b197b097a0849783807398537053a081405154903190925032509150815021509530 box30373_4_gram15_run0_eq (box30373_4_gram15_run32_eq)

def box30373_4_gram15 : Tree 12 := .close 45 0xb2a6a2434392a372ba8142512130321092b7b297b197a2b67285a18497839853825371538490ba80b1808450815031509230951092b7b297b197b097a0849783807398537053a081405154903190925032509150815021509530
private theorem box30373_4_gram15_checked : box30373_4_gram15.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box30373_4_gram15_run (by decide +kernel)

def box30373_4_gram13 : Tree 12 := .split 12 0x849032109853845395415490439040913190918098709510 0 5 (82858627947335) box30373_4_gram14 box30373_4_gram15
private theorem box30373_4_gram13_checked : box30373_4_gram13.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box30373_4_gram13_run box30373_4_gram13_left_eq box30373_4_gram13_right_eq box30373_4_gram14_checked box30373_4_gram15_checked

private def box30373_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram12_right.bind (run row30373Orientation.signs 32 0xb2a6a24343a24392a372a3424391ba814231b1808150315091309210321042a7b297b197b097a2b67285a19480935093a9839783985392538253215370537492a972a372ba8142519541b18071803250915081503150215095309510921092b7b197b097a2b67285a184809350939783985382537053954184905490ba80b18071803180325091509530b297b097328580935093978398538453a081405195415490439091808210a1948093a98398534091319091509530981095109210))).map Grid.toRows)
private def box30373_4_gram16_run0 : Option (Grid 12) := box30373_4_gram16_run0Rows.map Grid.ofRows
private theorem box30373_4_gram16_run0_eq : (box30373_4_gram12_right.bind (run row30373Orientation.signs 32 0xb2a6a24343a24392a372a3424391ba814231b1808150315091309210321042a7b297b197b097a2b67285a19480935093a9839783985392538253215370537492a972a372ba8142519541b18071803250915081503150215095309510921092b7b197b097a2b67285a184809350939783985382537053954184905490ba80b18071803180325091509530b297b097328580935093978398538453a081405195415490439091808210a1948093a98398534091319091509530981095109210)) = box30373_4_gram16_run0 := by decide +kernel

private def box30373_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram16_run0.bind (run row30373Orientation.signs 32 0xb2a6a24343a24392a372a3424391ba814231b1808150315091309210321042a7b297b197b097a2b67285a19480935093a9839783985392538253215370537492a972a372ba8142519541b18071803250915081503150215095309510921092b7b197b097a2b67285a184809350939783985382537053954184905490ba80))).map Grid.toRows)
private def box30373_4_gram16_run32 : Option (Grid 12) := box30373_4_gram16_run32Rows.map Grid.ofRows
private theorem box30373_4_gram16_run32_eq : (box30373_4_gram16_run0.bind (run row30373Orientation.signs 32 0xb2a6a24343a24392a372a3424391ba814231b1808150315091309210321042a7b297b197b097a2b67285a19480935093a9839783985392538253215370537492a972a372ba8142519541b18071803250915081503150215095309510921092b7b197b097a2b67285a184809350939783985382537053954184905490ba80)) = box30373_4_gram16_run32 := by decide +kernel

private def box30373_4_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram16_run32.bind (run row30373Orientation.signs 31 0xb2a6a24343a24392a372a3424391ba814231b1808150315091309210321042a7b297b197b097a2b67285a19480935093a983978398539253825321537053))).map Grid.toRows)
private def box30373_4_gram16_run64 : Option (Grid 12) := box30373_4_gram16_run64Rows.map Grid.ofRows
private theorem box30373_4_gram16_run64_eq : (box30373_4_gram16_run32.bind (run row30373Orientation.signs 31 0xb2a6a24343a24392a372a3424391ba814231b1808150315091309210321042a7b297b197b097a2b67285a19480935093a983978398539253825321537053)) = box30373_4_gram16_run64 := by decide +kernel

private theorem box30373_4_gram16_run : box30373_4_gram12_right.bind (run row30373Orientation.signs 95 0xb2a6a24343a24392a372a3424391ba814231b1808150315091309210321042a7b297b197b097a2b67285a19480935093a9839783985392538253215370537492a972a372ba8142519541b18071803250915081503150215095309510921092b7b197b097a2b67285a184809350939783985382537053954184905490ba80b18071803180325091509530b297b097328580935093978398538453a081405195415490439091808210a1948093a98398534091319091509530981095109210) = box30373_4_gram16_run64 :=
  run_from_eq row30373Orientation.signs 32 63 0xb2a6a24343a24392a372a3424391ba814231b1808150315091309210321042a7b297b197b097a2b67285a19480935093a9839783985392538253215370537492a972a372ba8142519541b18071803250915081503150215095309510921092b7b197b097a2b67285a184809350939783985382537053954184905490ba80b18071803180325091509530b297b097328580935093978398538453a081405195415490439091808210a1948093a98398534091319091509530981095109210 box30373_4_gram16_run0_eq (run_from_eq row30373Orientation.signs 32 31 0xb2a6a24343a24392a372a3424391ba814231b1808150315091309210321042a7b297b197b097a2b67285a19480935093a9839783985392538253215370537492a972a372ba8142519541b18071803250915081503150215095309510921092b7b197b097a2b67285a184809350939783985382537053954184905490ba80 box30373_4_gram16_run32_eq (box30373_4_gram16_run64_eq))

def box30373_4_gram16 : Tree 12 := .close 95 0xb2a6a24343a24392a372a3424391ba814231b1808150315091309210321042a7b297b197b097a2b67285a19480935093a9839783985392538253215370537492a972a372ba8142519541b18071803250915081503150215095309510921092b7b197b097a2b67285a184809350939783985382537053954184905490ba80b18071803180325091509530b297b097328580935093978398538453a081405195415490439091808210a1948093a98398534091319091509530981095109210
private theorem box30373_4_gram16_checked : box30373_4_gram16.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box30373_4_gram16_run (by decide +kernel)

def box30373_4_gram12 : Tree 12 := .split 14 0x91809172718092b77285807382537053821070859853805321509530 0 9 (140456383932266) box30373_4_gram13 box30373_4_gram16
private theorem box30373_4_gram12_checked : box30373_4_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box30373_4_gram12_run box30373_4_gram12_left_eq box30373_4_gram12_right_eq box30373_4_gram13_checked box30373_4_gram16_checked

def box30373_4_gram10 : Tree 12 := .split 1 0xb093 0 5 (61207398607527) box30373_4_gram11 box30373_4_gram12
private theorem box30373_4_gram10_checked : box30373_4_gram10.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box30373_4_gram10_run box30373_4_gram10_left_eq box30373_4_gram10_right_eq box30373_4_gram11_checked box30373_4_gram12_checked

private theorem box30373_4_gram17_run : box30373_4_gram9_right.bind (run row30373Orientation.signs 0 0x0) = box30373_4_gram9_right :=
  run_from_zero row30373Orientation.signs 0 box30373_4_gram9_right

private def box30373_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram9_right 0 0 0 5 (61207398607527) false).map Grid.toRows)
private def box30373_4_gram17_left : Option (Grid 12) := box30373_4_gram17_leftRows.map Grid.ofRows
private theorem box30373_4_gram17_left_eq : splitChild? row30373Orientation.signs box30373_4_gram9_right 0 0 0 5 (61207398607527) false = box30373_4_gram17_left := by decide +kernel

private def box30373_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram9_right 0 0 0 5 (61207398607527) true).map Grid.toRows)
private def box30373_4_gram17_right : Option (Grid 12) := box30373_4_gram17_rightRows.map Grid.ofRows
private theorem box30373_4_gram17_right_eq : splitChild? row30373Orientation.signs box30373_4_gram9_right 0 0 0 5 (61207398607527) true = box30373_4_gram17_right := by decide +kernel

private def box30373_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram17_left.bind (run row30373Orientation.signs 2 0x20512150))).map Grid.toRows)
private def box30373_4_gram18_run0 : Option (Grid 12) := box30373_4_gram18_run0Rows.map Grid.ofRows
private theorem box30373_4_gram18_run0_eq : (box30373_4_gram17_left.bind (run row30373Orientation.signs 2 0x20512150)) = box30373_4_gram18_run0 := by decide +kernel

private theorem box30373_4_gram18_run : box30373_4_gram17_left.bind (run row30373Orientation.signs 2 0x20512150) = box30373_4_gram18_run0 :=
  box30373_4_gram18_run0_eq

def box30373_4_gram18 : Tree 12 := .close 2 0x20512150
private theorem box30373_4_gram18_checked : box30373_4_gram18.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box30373_4_gram18_run (by decide +kernel)

private def box30373_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram17_right.bind (run row30373Orientation.signs 29 0x90519150953095105093905395109053951090539510905391309510318791727180923072853285807382537053821070859253805321509530))).map Grid.toRows)
private def box30373_4_gram19_run0 : Option (Grid 12) := box30373_4_gram19_run0Rows.map Grid.ofRows
private theorem box30373_4_gram19_run0_eq : (box30373_4_gram17_right.bind (run row30373Orientation.signs 29 0x90519150953095105093905395109053951090539510905391309510318791727180923072853285807382537053821070859253805321509530)) = box30373_4_gram19_run0 := by decide +kernel

private theorem box30373_4_gram19_run : box30373_4_gram17_right.bind (run row30373Orientation.signs 29 0x90519150953095105093905395109053951090539510905391309510318791727180923072853285807382537053821070859253805321509530) = box30373_4_gram19_run0 :=
  box30373_4_gram19_run0_eq

def box30373_4_gram19 : Tree 12 := .close 29 0x90519150953095105093905395109053951090539510905391309510318791727180923072853285807382537053821070859253805321509530
private theorem box30373_4_gram19_checked : box30373_4_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box30373_4_gram19_run (by decide +kernel)

def box30373_4_gram17 : Tree 12 := .split 0 0x0 0 5 (61207398607527) box30373_4_gram18 box30373_4_gram19
private theorem box30373_4_gram17_checked : box30373_4_gram17.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box30373_4_gram17_run box30373_4_gram17_left_eq box30373_4_gram17_right_eq box30373_4_gram18_checked box30373_4_gram19_checked

def box30373_4_gram9 : Tree 12 := .split 2 0x92303270 0 9 (162182610179236) box30373_4_gram10 box30373_4_gram17
private theorem box30373_4_gram9_checked : box30373_4_gram9.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box30373_4_gram9_run box30373_4_gram9_left_eq box30373_4_gram9_right_eq box30373_4_gram10_checked box30373_4_gram17_checked

private def box30373_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram8_right.bind (run row30373Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box30373_4_gram20_run0 : Option (Grid 12) := box30373_4_gram20_run0Rows.map Grid.ofRows
private theorem box30373_4_gram20_run0_eq : (box30373_4_gram8_right.bind (run row30373Orientation.signs 2 0x32707053)) = box30373_4_gram20_run0 := by decide +kernel

private theorem box30373_4_gram20_run : box30373_4_gram8_right.bind (run row30373Orientation.signs 2 0x32707053) = box30373_4_gram20_run0 :=
  box30373_4_gram20_run0_eq

private def box30373_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram20_run0 0 0 0 9 (162182610179236) false).map Grid.toRows)
private def box30373_4_gram20_left : Option (Grid 12) := box30373_4_gram20_leftRows.map Grid.ofRows
private theorem box30373_4_gram20_left_eq : splitChild? row30373Orientation.signs box30373_4_gram20_run0 0 0 0 9 (162182610179236) false = box30373_4_gram20_left := by decide +kernel

private def box30373_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram20_run0 0 0 0 9 (162182610179236) true).map Grid.toRows)
private def box30373_4_gram20_right : Option (Grid 12) := box30373_4_gram20_rightRows.map Grid.ofRows
private theorem box30373_4_gram20_right_eq : splitChild? row30373Orientation.signs box30373_4_gram20_run0 0 0 0 9 (162182610179236) true = box30373_4_gram20_right := by decide +kernel

private def box30373_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram20_left.bind (run row30373Orientation.signs 9 0x5093b0729870951092b7b297509395309230))).map Grid.toRows)
private def box30373_4_gram21_run0 : Option (Grid 12) := box30373_4_gram21_run0Rows.map Grid.ofRows
private theorem box30373_4_gram21_run0_eq : (box30373_4_gram20_left.bind (run row30373Orientation.signs 9 0x5093b0729870951092b7b297509395309230)) = box30373_4_gram21_run0 := by decide +kernel

private theorem box30373_4_gram21_run : box30373_4_gram20_left.bind (run row30373Orientation.signs 9 0x5093b0729870951092b7b297509395309230) = box30373_4_gram21_run0 :=
  box30373_4_gram21_run0_eq

private def box30373_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram21_run0 0 0 0 5 (129441381736273) false).map Grid.toRows)
private def box30373_4_gram21_left : Option (Grid 12) := box30373_4_gram21_leftRows.map Grid.ofRows
private theorem box30373_4_gram21_left_eq : splitChild? row30373Orientation.signs box30373_4_gram21_run0 0 0 0 5 (129441381736273) false = box30373_4_gram21_left := by decide +kernel

private def box30373_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram21_run0 0 0 0 5 (129441381736273) true).map Grid.toRows)
private def box30373_4_gram21_right : Option (Grid 12) := box30373_4_gram21_rightRows.map Grid.ofRows
private theorem box30373_4_gram21_right_eq : splitChild? row30373Orientation.signs box30373_4_gram21_run0 0 0 0 5 (129441381736273) true = box30373_4_gram21_right := by decide +kernel

private def box30373_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram21_left.bind (run row30373Orientation.signs 32 0x219591a4a972a1809510921092b7b297a2b691a4a972a172a072ba80b780a2b6a072ba8092b7a2b6b072a072a081ba8071209210a2b67285a1948253b072ba803250915072858253b072a07291803270b297b0977285825370539172328071808250815092108210708580532150))).map Grid.toRows)
private def box30373_4_gram22_run0 : Option (Grid 12) := box30373_4_gram22_run0Rows.map Grid.ofRows
private theorem box30373_4_gram22_run0_eq : (box30373_4_gram21_left.bind (run row30373Orientation.signs 32 0x219591a4a972a1809510921092b7b297a2b691a4a972a172a072ba80b780a2b6a072ba8092b7a2b6b072a072a081ba8071209210a2b67285a1948253b072ba803250915072858253b072a07291803270b297b0977285825370539172328071808250815092108210708580532150)) = box30373_4_gram22_run0 := by decide +kernel

private def box30373_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram22_run0.bind (run row30373Orientation.signs 23 0x219591a4a972a1809510921092b7b297a2b691a4a972a172a072ba80b780a2b6a072ba8092b7a2b6b072a072a081))).map Grid.toRows)
private def box30373_4_gram22_run32 : Option (Grid 12) := box30373_4_gram22_run32Rows.map Grid.ofRows
private theorem box30373_4_gram22_run32_eq : (box30373_4_gram22_run0.bind (run row30373Orientation.signs 23 0x219591a4a972a1809510921092b7b297a2b691a4a972a172a072ba80b780a2b6a072ba8092b7a2b6b072a072a081)) = box30373_4_gram22_run32 := by decide +kernel

private theorem box30373_4_gram22_run : box30373_4_gram21_left.bind (run row30373Orientation.signs 55 0x219591a4a972a1809510921092b7b297a2b691a4a972a172a072ba80b780a2b6a072ba8092b7a2b6b072a072a081ba8071209210a2b67285a1948253b072ba803250915072858253b072a07291803270b297b0977285825370539172328071808250815092108210708580532150) = box30373_4_gram22_run32 :=
  run_from_eq row30373Orientation.signs 32 23 0x219591a4a972a1809510921092b7b297a2b691a4a972a172a072ba80b780a2b6a072ba8092b7a2b6b072a072a081ba8071209210a2b67285a1948253b072ba803250915072858253b072a07291803270b297b0977285825370539172328071808250815092108210708580532150 box30373_4_gram22_run0_eq (box30373_4_gram22_run32_eq)

def box30373_4_gram22 : Tree 12 := .close 55 0x219591a4a972a1809510921092b7b297a2b691a4a972a172a072ba80b780a2b6a072ba8092b7a2b6b072a072a081ba8071209210a2b67285a1948253b072ba803250915072858253b072a07291803270b297b0977285825370539172328071808250815092108210708580532150
private theorem box30373_4_gram22_checked : box30373_4_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box30373_4_gram22_run (by decide +kernel)

private def box30373_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram21_right.bind (run row30373Orientation.signs 32 0x612061a821a860a861a7a2b6a1948093a972a0729052a08186b076b0ba80927082709150215092b7b297b097a2b672858175809386b2b072a07260729052a08176b0ba80b780718082707120821092b7b297b097a276769572858175a1947093509397839853b052a081b58071809270827091502150953071208210b597b297b097809370935093978398539053705391726052925021509530))).map Grid.toRows)
private def box30373_4_gram23_run0 : Option (Grid 12) := box30373_4_gram23_run0Rows.map Grid.ofRows
private theorem box30373_4_gram23_run0_eq : (box30373_4_gram21_right.bind (run row30373Orientation.signs 32 0x612061a821a860a861a7a2b6a1948093a972a0729052a08186b076b0ba80927082709150215092b7b297b097a2b672858175809386b2b072a07260729052a08176b0ba80b780718082707120821092b7b297b097a276769572858175a1947093509397839853b052a081b58071809270827091502150953071208210b597b297b097809370935093978398539053705391726052925021509530)) = box30373_4_gram23_run0 := by decide +kernel

private def box30373_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram23_run0.bind (run row30373Orientation.signs 32 0x612061a821a860a861a7a2b6a1948093a972a0729052a08186b076b0ba80927082709150215092b7b297b097a2b672858175809386b2b072a07260729052a08176b0ba80b780718082707120821092b7b297b097a27676957285))).map Grid.toRows)
private def box30373_4_gram23_run32 : Option (Grid 12) := box30373_4_gram23_run32Rows.map Grid.ofRows
private theorem box30373_4_gram23_run32_eq : (box30373_4_gram23_run0.bind (run row30373Orientation.signs 32 0x612061a821a860a861a7a2b6a1948093a972a0729052a08186b076b0ba80927082709150215092b7b297b097a2b672858175809386b2b072a07260729052a08176b0ba80b780718082707120821092b7b297b097a27676957285)) = box30373_4_gram23_run32 := by decide +kernel

private def box30373_4_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram23_run32.bind (run row30373Orientation.signs 13 0x612061a821a860a861a7a2b6a1948093a972a0729052a08186b0))).map Grid.toRows)
private def box30373_4_gram23_run64 : Option (Grid 12) := box30373_4_gram23_run64Rows.map Grid.ofRows
private theorem box30373_4_gram23_run64_eq : (box30373_4_gram23_run32.bind (run row30373Orientation.signs 13 0x612061a821a860a861a7a2b6a1948093a972a0729052a08186b0)) = box30373_4_gram23_run64 := by decide +kernel

private theorem box30373_4_gram23_run : box30373_4_gram21_right.bind (run row30373Orientation.signs 77 0x612061a821a860a861a7a2b6a1948093a972a0729052a08186b076b0ba80927082709150215092b7b297b097a2b672858175809386b2b072a07260729052a08176b0ba80b780718082707120821092b7b297b097a276769572858175a1947093509397839853b052a081b58071809270827091502150953071208210b597b297b097809370935093978398539053705391726052925021509530) = box30373_4_gram23_run64 :=
  run_from_eq row30373Orientation.signs 32 45 0x612061a821a860a861a7a2b6a1948093a972a0729052a08186b076b0ba80927082709150215092b7b297b097a2b672858175809386b2b072a07260729052a08176b0ba80b780718082707120821092b7b297b097a276769572858175a1947093509397839853b052a081b58071809270827091502150953071208210b597b297b097809370935093978398539053705391726052925021509530 box30373_4_gram23_run0_eq (run_from_eq row30373Orientation.signs 32 13 0x612061a821a860a861a7a2b6a1948093a972a0729052a08186b076b0ba80927082709150215092b7b297b097a2b672858175809386b2b072a07260729052a08176b0ba80b780718082707120821092b7b297b097a27676957285 box30373_4_gram23_run32_eq (box30373_4_gram23_run64_eq))

def box30373_4_gram23 : Tree 12 := .close 77 0x612061a821a860a861a7a2b6a1948093a972a0729052a08186b076b0ba80927082709150215092b7b297b097a2b672858175809386b2b072a07260729052a08176b0ba80b780718082707120821092b7b297b097a276769572858175a1947093509397839853b052a081b58071809270827091502150953071208210b597b297b097809370935093978398539053705391726052925021509530
private theorem box30373_4_gram23_checked : box30373_4_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box30373_4_gram23_run (by decide +kernel)

def box30373_4_gram21 : Tree 12 := .split 9 0x5093b0729870951092b7b297509395309230 0 5 (129441381736273) box30373_4_gram22 box30373_4_gram23
private theorem box30373_4_gram21_checked : box30373_4_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box30373_4_gram21_run box30373_4_gram21_left_eq box30373_4_gram21_right_eq box30373_4_gram22_checked box30373_4_gram23_checked

private def box30373_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram20_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
private def box30373_4_gram24_run0 : Option (Grid 12) := box30373_4_gram24_run0Rows.map Grid.ofRows
private theorem box30373_4_gram24_run0_eq : (box30373_4_gram20_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_4_gram24_run0 := by decide +kernel

private theorem box30373_4_gram24_run : box30373_4_gram20_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_4_gram24_run0 :=
  box30373_4_gram24_run0_eq

private def box30373_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram24_run0 0 0 0 5 (143825263011929) false).map Grid.toRows)
private def box30373_4_gram24_left : Option (Grid 12) := box30373_4_gram24_leftRows.map Grid.ofRows
private theorem box30373_4_gram24_left_eq : splitChild? row30373Orientation.signs box30373_4_gram24_run0 0 0 0 5 (143825263011929) false = box30373_4_gram24_left := by decide +kernel

private def box30373_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram24_run0 0 0 0 5 (143825263011929) true).map Grid.toRows)
private def box30373_4_gram24_right : Option (Grid 12) := box30373_4_gram24_rightRows.map Grid.ofRows
private theorem box30373_4_gram24_right_eq : splitChild? row30373Orientation.signs box30373_4_gram24_run0 0 0 0 5 (143825263011929) true = box30373_4_gram24_right := by decide +kernel

private def box30373_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram24_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_4_gram25_run0 : Option (Grid 12) := box30373_4_gram25_run0Rows.map Grid.ofRows
private theorem box30373_4_gram25_run0_eq : (box30373_4_gram24_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_4_gram25_run0 := by decide +kernel

private theorem box30373_4_gram25_run : box30373_4_gram24_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_4_gram25_run0 :=
  box30373_4_gram25_run0_eq

private def box30373_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram25_run0 0 0 0 9 (183908836426206) false).map Grid.toRows)
private def box30373_4_gram25_left : Option (Grid 12) := box30373_4_gram25_leftRows.map Grid.ofRows
private theorem box30373_4_gram25_left_eq : splitChild? row30373Orientation.signs box30373_4_gram25_run0 0 0 0 9 (183908836426206) false = box30373_4_gram25_left := by decide +kernel

private def box30373_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram25_run0 0 0 0 9 (183908836426206) true).map Grid.toRows)
private def box30373_4_gram25_right : Option (Grid 12) := box30373_4_gram25_rightRows.map Grid.ofRows
private theorem box30373_4_gram25_right_eq : splitChild? row30373Orientation.signs box30373_4_gram25_run0 0 0 0 9 (183908836426206) true = box30373_4_gram25_right := by decide +kernel

private def box30373_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram25_left.bind (run row30373Orientation.signs 5 0x80939853987095109210))).map Grid.toRows)
private def box30373_4_gram26_run0 : Option (Grid 12) := box30373_4_gram26_run0Rows.map Grid.ofRows
private theorem box30373_4_gram26_run0_eq : (box30373_4_gram25_left.bind (run row30373Orientation.signs 5 0x80939853987095109210)) = box30373_4_gram26_run0 := by decide +kernel

private theorem box30373_4_gram26_run : box30373_4_gram25_left.bind (run row30373Orientation.signs 5 0x80939853987095109210) = box30373_4_gram26_run0 :=
  box30373_4_gram26_run0_eq

private def box30373_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram26_run0 0 0 0 5 (124167560149536) false).map Grid.toRows)
private def box30373_4_gram26_left : Option (Grid 12) := box30373_4_gram26_leftRows.map Grid.ofRows
private theorem box30373_4_gram26_left_eq : splitChild? row30373Orientation.signs box30373_4_gram26_run0 0 0 0 5 (124167560149536) false = box30373_4_gram26_left := by decide +kernel

private def box30373_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram26_run0 0 0 0 5 (124167560149536) true).map Grid.toRows)
private def box30373_4_gram26_right : Option (Grid 12) := box30373_4_gram26_rightRows.map Grid.ofRows
private theorem box30373_4_gram26_right_eq : splitChild? row30373Orientation.signs box30373_4_gram26_run0 0 0 0 5 (124167560149536) true = box30373_4_gram26_right := by decide +kernel

private def box30373_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram26_left.bind (run row30373Orientation.signs 7 0x9053905191509510915292509530))).map Grid.toRows)
private def box30373_4_gram27_run0 : Option (Grid 12) := box30373_4_gram27_run0Rows.map Grid.ofRows
private theorem box30373_4_gram27_run0_eq : (box30373_4_gram26_left.bind (run row30373Orientation.signs 7 0x9053905191509510915292509530)) = box30373_4_gram27_run0 := by decide +kernel

private theorem box30373_4_gram27_run : box30373_4_gram26_left.bind (run row30373Orientation.signs 7 0x9053905191509510915292509530) = box30373_4_gram27_run0 :=
  box30373_4_gram27_run0_eq

def box30373_4_gram27 : Tree 12 := .close 7 0x9053905191509510915292509530
private theorem box30373_4_gram27_checked : box30373_4_gram27.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box30373_4_gram27_run (by decide +kernel)

private def box30373_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram26_right.bind (run row30373Orientation.signs 32 0xa21021a8a2b6a194a972a072a081ba80a2b6a194a972a072ba80b097a2b67285a072ba80b780827092b7b297b097a2b67285ba80a081b78082709210b297b097a0977285a19497839853827091509510921091727120921082107053925021509510))).map Grid.toRows)
private def box30373_4_gram28_run0 : Option (Grid 12) := box30373_4_gram28_run0Rows.map Grid.ofRows
private theorem box30373_4_gram28_run0_eq : (box30373_4_gram26_right.bind (run row30373Orientation.signs 32 0xa21021a8a2b6a194a972a072a081ba80a2b6a194a972a072ba80b097a2b67285a072ba80b780827092b7b297b097a2b67285ba80a081b78082709210b297b097a0977285a19497839853827091509510921091727120921082107053925021509510)) = box30373_4_gram28_run0 := by decide +kernel

private def box30373_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram28_run0.bind (run row30373Orientation.signs 17 0xa21021a8a2b6a194a972a072a081ba80a2b6a194a972a072ba80b097a2b67285a072))).map Grid.toRows)
private def box30373_4_gram28_run32 : Option (Grid 12) := box30373_4_gram28_run32Rows.map Grid.ofRows
private theorem box30373_4_gram28_run32_eq : (box30373_4_gram28_run0.bind (run row30373Orientation.signs 17 0xa21021a8a2b6a194a972a072a081ba80a2b6a194a972a072ba80b097a2b67285a072)) = box30373_4_gram28_run32 := by decide +kernel

private theorem box30373_4_gram28_run : box30373_4_gram26_right.bind (run row30373Orientation.signs 49 0xa21021a8a2b6a194a972a072a081ba80a2b6a194a972a072ba80b097a2b67285a072ba80b780827092b7b297b097a2b67285ba80a081b78082709210b297b097a0977285a19497839853827091509510921091727120921082107053925021509510) = box30373_4_gram28_run32 :=
  run_from_eq row30373Orientation.signs 32 17 0xa21021a8a2b6a194a972a072a081ba80a2b6a194a972a072ba80b097a2b67285a072ba80b780827092b7b297b097a2b67285ba80a081b78082709210b297b097a0977285a19497839853827091509510921091727120921082107053925021509510 box30373_4_gram28_run0_eq (box30373_4_gram28_run32_eq)

def box30373_4_gram28 : Tree 12 := .close 49 0xa21021a8a2b6a194a972a072a081ba80a2b6a194a972a072ba80b097a2b67285a072ba80b780827092b7b297b097a2b67285ba80a081b78082709210b297b097a0977285a19497839853827091509510921091727120921082107053925021509510
private theorem box30373_4_gram28_checked : box30373_4_gram28.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box30373_4_gram28_run (by decide +kernel)

def box30373_4_gram26 : Tree 12 := .split 5 0x80939853987095109210 0 5 (124167560149536) box30373_4_gram27 box30373_4_gram28
private theorem box30373_4_gram26_checked : box30373_4_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box30373_4_gram26_run box30373_4_gram26_left_eq box30373_4_gram26_right_eq box30373_4_gram27_checked box30373_4_gram28_checked

private def box30373_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram25_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
private def box30373_4_gram29_run0 : Option (Grid 12) := box30373_4_gram29_run0Rows.map Grid.ofRows
private theorem box30373_4_gram29_run0_eq : (box30373_4_gram25_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_4_gram29_run0 := by decide +kernel

private theorem box30373_4_gram29_run : box30373_4_gram25_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_4_gram29_run0 :=
  box30373_4_gram29_run0_eq

private def box30373_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram29_run0 0 0 0 5 (124167560149536) false).map Grid.toRows)
private def box30373_4_gram29_left : Option (Grid 12) := box30373_4_gram29_leftRows.map Grid.ofRows
private theorem box30373_4_gram29_left_eq : splitChild? row30373Orientation.signs box30373_4_gram29_run0 0 0 0 5 (124167560149536) false = box30373_4_gram29_left := by decide +kernel

private def box30373_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram29_run0 0 0 0 5 (124167560149536) true).map Grid.toRows)
private def box30373_4_gram29_right : Option (Grid 12) := box30373_4_gram29_rightRows.map Grid.ofRows
private theorem box30373_4_gram29_right_eq : splitChild? row30373Orientation.signs box30373_4_gram29_run0 0 0 0 5 (124167560149536) true = box30373_4_gram29_right := by decide +kernel

private def box30373_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram29_left.bind (run row30373Orientation.signs 4 0x9510905395309510))).map Grid.toRows)
private def box30373_4_gram30_run0 : Option (Grid 12) := box30373_4_gram30_run0Rows.map Grid.ofRows
private theorem box30373_4_gram30_run0_eq : (box30373_4_gram29_left.bind (run row30373Orientation.signs 4 0x9510905395309510)) = box30373_4_gram30_run0 := by decide +kernel

private theorem box30373_4_gram30_run : box30373_4_gram29_left.bind (run row30373Orientation.signs 4 0x9510905395309510) = box30373_4_gram30_run0 :=
  box30373_4_gram30_run0_eq

def box30373_4_gram30 : Tree 12 := .close 4 0x9510905395309510
private theorem box30373_4_gram30_checked : box30373_4_gram30.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box30373_4_gram30_run (by decide +kernel)

private def box30373_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram29_right.bind (run row30373Orientation.signs 9 0x958391729870712031209210705332502150))).map Grid.toRows)
private def box30373_4_gram31_run0 : Option (Grid 12) := box30373_4_gram31_run0Rows.map Grid.ofRows
private theorem box30373_4_gram31_run0_eq : (box30373_4_gram29_right.bind (run row30373Orientation.signs 9 0x958391729870712031209210705332502150)) = box30373_4_gram31_run0 := by decide +kernel

private theorem box30373_4_gram31_run : box30373_4_gram29_right.bind (run row30373Orientation.signs 9 0x958391729870712031209210705332502150) = box30373_4_gram31_run0 :=
  box30373_4_gram31_run0_eq

private def box30373_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram31_run0 0 0 0 9 (194771949549691) false).map Grid.toRows)
private def box30373_4_gram31_left : Option (Grid 12) := box30373_4_gram31_leftRows.map Grid.ofRows
private theorem box30373_4_gram31_left_eq : splitChild? row30373Orientation.signs box30373_4_gram31_run0 0 0 0 9 (194771949549691) false = box30373_4_gram31_left := by decide +kernel

private def box30373_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_4_gram31_run0 0 0 0 9 (194771949549691) true).map Grid.toRows)
private def box30373_4_gram31_right : Option (Grid 12) := box30373_4_gram31_rightRows.map Grid.ofRows
private theorem box30373_4_gram31_right_eq : splitChild? row30373Orientation.signs box30373_4_gram31_run0 0 0 0 9 (194771949549691) true = box30373_4_gram31_right := by decide +kernel

private def box30373_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram31_left.bind (run row30373Orientation.signs 23 0xb2a6a281ba80a194a972a072a2b6ba80b297b097a081b78092108210b097a097a194809370939783985391509510))).map Grid.toRows)
private def box30373_4_gram32_run0 : Option (Grid 12) := box30373_4_gram32_run0Rows.map Grid.ofRows
private theorem box30373_4_gram32_run0_eq : (box30373_4_gram31_left.bind (run row30373Orientation.signs 23 0xb2a6a281ba80a194a972a072a2b6ba80b297b097a081b78092108210b097a097a194809370939783985391509510)) = box30373_4_gram32_run0 := by decide +kernel

private theorem box30373_4_gram32_run : box30373_4_gram31_left.bind (run row30373Orientation.signs 23 0xb2a6a281ba80a194a972a072a2b6ba80b297b097a081b78092108210b097a097a194809370939783985391509510) = box30373_4_gram32_run0 :=
  box30373_4_gram32_run0_eq

def box30373_4_gram32 : Tree 12 := .close 23 0xb2a6a281ba80a194a972a072a2b6ba80b297b097a081b78092108210b097a097a194809370939783985391509510
private theorem box30373_4_gram32_checked : box30373_4_gram32.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box30373_4_gram32_run (by decide +kernel)

private def box30373_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram31_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a62195728591a4a194a182a972ba6282a1a281a180ba70a2b6a194a972a072ba70b297b097a2b6a072ba80b780b097a2b6ba80b78071808210b297b097a0978093709397839853a081b78095109210b097a194809397839853915091309510))).map Grid.toRows)
private def box30373_4_gram33_run0 : Option (Grid 12) := box30373_4_gram33_run0Rows.map Grid.ofRows
private theorem box30373_4_gram33_run0_eq : (box30373_4_gram31_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a62195728591a4a194a182a972ba6282a1a281a180ba70a2b6a194a972a072ba70b297b097a2b6a072ba80b780b097a2b6ba80b78071808210b297b097a0978093709397839853a081b78095109210b097a194809397839853915091309510)) = box30373_4_gram33_run0 := by decide +kernel

private def box30373_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram33_run0.bind (run row30373Orientation.signs 18 0x21a7a2b6b2a62195728591a4a194a182a972ba6282a1a281a180ba70a2b6a194a972a072))).map Grid.toRows)
private def box30373_4_gram33_run32 : Option (Grid 12) := box30373_4_gram33_run32Rows.map Grid.ofRows
private theorem box30373_4_gram33_run32_eq : (box30373_4_gram33_run0.bind (run row30373Orientation.signs 18 0x21a7a2b6b2a62195728591a4a194a182a972ba6282a1a281a180ba70a2b6a194a972a072)) = box30373_4_gram33_run32 := by decide +kernel

private theorem box30373_4_gram33_run : box30373_4_gram31_right.bind (run row30373Orientation.signs 50 0x21a7a2b6b2a62195728591a4a194a182a972ba6282a1a281a180ba70a2b6a194a972a072ba70b297b097a2b6a072ba80b780b097a2b6ba80b78071808210b297b097a0978093709397839853a081b78095109210b097a194809397839853915091309510) = box30373_4_gram33_run32 :=
  run_from_eq row30373Orientation.signs 32 18 0x21a7a2b6b2a62195728591a4a194a182a972ba6282a1a281a180ba70a2b6a194a972a072ba70b297b097a2b6a072ba80b780b097a2b6ba80b78071808210b297b097a0978093709397839853a081b78095109210b097a194809397839853915091309510 box30373_4_gram33_run0_eq (box30373_4_gram33_run32_eq)

def box30373_4_gram33 : Tree 12 := .close 50 0x21a7a2b6b2a62195728591a4a194a182a972ba6282a1a281a180ba70a2b6a194a972a072ba70b297b097a2b6a072ba80b780b097a2b6ba80b78071808210b297b097a0978093709397839853a081b78095109210b097a194809397839853915091309510
private theorem box30373_4_gram33_checked : box30373_4_gram33.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box30373_4_gram33_run (by decide +kernel)

def box30373_4_gram31 : Tree 12 := .split 9 0x958391729870712031209210705332502150 0 9 (194771949549691) box30373_4_gram32 box30373_4_gram33
private theorem box30373_4_gram31_checked : box30373_4_gram31.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box30373_4_gram31_run box30373_4_gram31_left_eq box30373_4_gram31_right_eq box30373_4_gram32_checked box30373_4_gram33_checked

def box30373_4_gram29 : Tree 12 := .split 1 0x9130 0 5 (124167560149536) box30373_4_gram30 box30373_4_gram31
private theorem box30373_4_gram29_checked : box30373_4_gram29.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box30373_4_gram29_run box30373_4_gram29_left_eq box30373_4_gram29_right_eq box30373_4_gram30_checked box30373_4_gram31_checked

def box30373_4_gram25 : Tree 12 := .split 1 0x2150 0 9 (183908836426206) box30373_4_gram26 box30373_4_gram29
private theorem box30373_4_gram25_checked : box30373_4_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box30373_4_gram25_run box30373_4_gram25_left_eq box30373_4_gram25_right_eq box30373_4_gram26_checked box30373_4_gram29_checked

private def box30373_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_4_gram24_right.bind (run row30373Orientation.signs 1 0x5130))).map Grid.toRows)
private def box30373_4_gram34_run0 : Option (Grid 12) := box30373_4_gram34_run0Rows.map Grid.ofRows
private theorem box30373_4_gram34_run0_eq : (box30373_4_gram24_right.bind (run row30373Orientation.signs 1 0x5130)) = box30373_4_gram34_run0 := by decide +kernel

private theorem box30373_4_gram34_run : box30373_4_gram24_right.bind (run row30373Orientation.signs 1 0x5130) = box30373_4_gram34_run0 :=
  box30373_4_gram34_run0_eq

def box30373_4_gram34 : Tree 12 := .close 1 0x5130
private theorem box30373_4_gram34_checked : box30373_4_gram34.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box30373_4_gram34_run (by decide +kernel)

def box30373_4_gram24 : Tree 12 := .split 1 0x9130 0 5 (143825263011929) box30373_4_gram25 box30373_4_gram34
private theorem box30373_4_gram24_checked : box30373_4_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box30373_4_gram24_run box30373_4_gram24_left_eq box30373_4_gram24_right_eq box30373_4_gram25_checked box30373_4_gram34_checked

def box30373_4_gram20 : Tree 12 := .split 2 0x32707053 0 9 (162182610179236) box30373_4_gram21 box30373_4_gram24
private theorem box30373_4_gram20_checked : box30373_4_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box30373_4_gram20_run box30373_4_gram20_left_eq box30373_4_gram20_right_eq box30373_4_gram21_checked box30373_4_gram24_checked

def box30373_4_gram8 : Tree 12 := .split 0 0x0 0 5 (104509857287144) box30373_4_gram9 box30373_4_gram20
theorem box30373_4_gram8_checked : box30373_4_gram8.checkToFrom row30373Orientation.signs (fun _ => false) box30373_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_4_gram8_run box30373_4_gram8_left_eq box30373_4_gram8_right_eq box30373_4_gram9_checked box30373_4_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
