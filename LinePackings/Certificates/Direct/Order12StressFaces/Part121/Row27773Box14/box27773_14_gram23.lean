module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.Bounds

/-! # Gram checks for row 27773 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram22_left.bind (run row27773Orientation.signs 1 0x7032))).map Grid.toRows)
private def box27773_14_gram23_run0 : Option (Grid 12) := box27773_14_gram23_run0Rows.map Grid.ofRows
private theorem box27773_14_gram23_run0_eq : (box27773_14_gram22_left.bind (run row27773Orientation.signs 1 0x7032)) = box27773_14_gram23_run0 := by decide +kernel

private theorem box27773_14_gram23_run : box27773_14_gram22_left.bind (run row27773Orientation.signs 1 0x7032) = box27773_14_gram23_run0 :=
  box27773_14_gram23_run0_eq

private def box27773_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram23_run0 0 0 1 2 (76520715190640) false).map Grid.toRows)
private def box27773_14_gram23_left : Option (Grid 12) := box27773_14_gram23_leftRows.map Grid.ofRows
private theorem box27773_14_gram23_left_eq : splitChild? row27773Orientation.signs box27773_14_gram23_run0 0 0 1 2 (76520715190640) false = box27773_14_gram23_left := by decide +kernel

private def box27773_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram23_run0 0 0 1 2 (76520715190640) true).map Grid.toRows)
private def box27773_14_gram23_right : Option (Grid 12) := box27773_14_gram23_rightRows.map Grid.ofRows
private theorem box27773_14_gram23_right_eq : splitChild? row27773Orientation.signs box27773_14_gram23_run0 0 0 1 2 (76520715190640) true = box27773_14_gram23_right := by decide +kernel

private def box27773_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram23_left.bind (run row27773Orientation.signs 19 0x925390539540905360727021954071549053a287b26475328271435142517321532152103210))).map Grid.toRows)
private def box27773_14_gram24_run0 : Option (Grid 12) := box27773_14_gram24_run0Rows.map Grid.ofRows
private theorem box27773_14_gram24_run0_eq : (box27773_14_gram23_left.bind (run row27773Orientation.signs 19 0x925390539540905360727021954071549053a287b26475328271435142517321532152103210)) = box27773_14_gram24_run0 := by decide +kernel

private theorem box27773_14_gram24_run : box27773_14_gram23_left.bind (run row27773Orientation.signs 19 0x925390539540905360727021954071549053a287b26475328271435142517321532152103210) = box27773_14_gram24_run0 :=
  box27773_14_gram24_run0_eq

private def box27773_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram24_run0 0 0 0 5 (87908738490621) false).map Grid.toRows)
private def box27773_14_gram24_left : Option (Grid 12) := box27773_14_gram24_leftRows.map Grid.ofRows
private theorem box27773_14_gram24_left_eq : splitChild? row27773Orientation.signs box27773_14_gram24_run0 0 0 0 5 (87908738490621) false = box27773_14_gram24_left := by decide +kernel

private def box27773_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram24_run0 0 0 0 5 (87908738490621) true).map Grid.toRows)
private def box27773_14_gram24_right : Option (Grid 12) := box27773_14_gram24_rightRows.map Grid.ofRows
private theorem box27773_14_gram24_right_eq : splitChild? row27773Orientation.signs box27773_14_gram24_run0 0 0 0 5 (87908738490621) true = box27773_14_gram24_right := by decide +kernel

private def box27773_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram24_left.bind (run row27773Orientation.signs 32 0x21a8a2b6b276b2a5a685a265a165a6b486b4b7648672615276328271a4b0b490a450a64085ba52b6b276b8a5b2a5a065b864b764b06473547154b593a0839053867263726072a352b05276327532a27182717321b490a45095408430a2b6847686a5b2a5b365a065b06471547054b593a0839053b043867263726072a352853275328032a781a671a27182717321b49095406120b365b065b064735471547054b593905363726072b36276327532a7817321b490435095408530a475a265b264b0647354715470549053b49264726372b06263526152605275328032405142317321532143509250325095405210))).map Grid.toRows)
private def box27773_14_gram25_run0 : Option (Grid 12) := box27773_14_gram25_run0Rows.map Grid.ofRows
private theorem box27773_14_gram25_run0_eq : (box27773_14_gram24_left.bind (run row27773Orientation.signs 32 0x21a8a2b6b276b2a5a685a265a165a6b486b4b7648672615276328271a4b0b490a450a64085ba52b6b276b8a5b2a5a065b864b764b06473547154b593a0839053867263726072a352b05276327532a27182717321b490a45095408430a2b6847686a5b2a5b365a065b06471547054b593a0839053b043867263726072a352853275328032a781a671a27182717321b49095406120b365b065b064735471547054b593905363726072b36276327532a7817321b490435095408530a475a265b264b0647354715470549053b49264726372b06263526152605275328032405142317321532143509250325095405210)) = box27773_14_gram25_run0 := by decide +kernel

private def box27773_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram25_run0.bind (run row27773Orientation.signs 32 0x21a8a2b6b276b2a5a685a265a165a6b486b4b7648672615276328271a4b0b490a450a64085ba52b6b276b8a5b2a5a065b864b764b06473547154b593a0839053867263726072a352b05276327532a27182717321b490a45095408430a2b6847686a5b2a5b365a065b06471547054b593a0839053b043867263726072a352853275328032a781a671a27182717321b49095406120b365b065b064735471547054b593905363726072b36276327532))).map Grid.toRows)
private def box27773_14_gram25_run32 : Option (Grid 12) := box27773_14_gram25_run32Rows.map Grid.ofRows
private theorem box27773_14_gram25_run32_eq : (box27773_14_gram25_run0.bind (run row27773Orientation.signs 32 0x21a8a2b6b276b2a5a685a265a165a6b486b4b7648672615276328271a4b0b490a450a64085ba52b6b276b8a5b2a5a065b864b764b06473547154b593a0839053867263726072a352b05276327532a27182717321b490a45095408430a2b6847686a5b2a5b365a065b06471547054b593a0839053b043867263726072a352853275328032a781a671a27182717321b49095406120b365b065b064735471547054b593905363726072b36276327532)) = box27773_14_gram25_run32 := by decide +kernel

private def box27773_14_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram25_run32.bind (run row27773Orientation.signs 32 0x21a8a2b6b276b2a5a685a265a165a6b486b4b7648672615276328271a4b0b490a450a64085ba52b6b276b8a5b2a5a065b864b764b06473547154b593a0839053867263726072a352b05276327532a27182717321b490a45095408430a2b6847686a5b2a5b365a065b06471547054))).map Grid.toRows)
private def box27773_14_gram25_run64 : Option (Grid 12) := box27773_14_gram25_run64Rows.map Grid.ofRows
private theorem box27773_14_gram25_run64_eq : (box27773_14_gram25_run32.bind (run row27773Orientation.signs 32 0x21a8a2b6b276b2a5a685a265a165a6b486b4b7648672615276328271a4b0b490a450a64085ba52b6b276b8a5b2a5a065b864b764b06473547154b593a0839053867263726072a352b05276327532a27182717321b490a45095408430a2b6847686a5b2a5b365a065b06471547054)) = box27773_14_gram25_run64 := by decide +kernel

private def box27773_14_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram25_run64.bind (run row27773Orientation.signs 23 0x21a8a2b6b276b2a5a685a265a165a6b486b4b7648672615276328271a4b0b490a450a64085ba52b6b276b8a5b2a5))).map Grid.toRows)
private def box27773_14_gram25_run96 : Option (Grid 12) := box27773_14_gram25_run96Rows.map Grid.ofRows
private theorem box27773_14_gram25_run96_eq : (box27773_14_gram25_run64.bind (run row27773Orientation.signs 23 0x21a8a2b6b276b2a5a685a265a165a6b486b4b7648672615276328271a4b0b490a450a64085ba52b6b276b8a5b2a5)) = box27773_14_gram25_run96 := by decide +kernel

private theorem box27773_14_gram25_run : box27773_14_gram24_left.bind (run row27773Orientation.signs 119 0x21a8a2b6b276b2a5a685a265a165a6b486b4b7648672615276328271a4b0b490a450a64085ba52b6b276b8a5b2a5a065b864b764b06473547154b593a0839053867263726072a352b05276327532a27182717321b490a45095408430a2b6847686a5b2a5b365a065b06471547054b593a0839053b043867263726072a352853275328032a781a671a27182717321b49095406120b365b065b064735471547054b593905363726072b36276327532a7817321b490435095408530a475a265b264b0647354715470549053b49264726372b06263526152605275328032405142317321532143509250325095405210) = box27773_14_gram25_run96 :=
  run_from_eq row27773Orientation.signs 32 87 0x21a8a2b6b276b2a5a685a265a165a6b486b4b7648672615276328271a4b0b490a450a64085ba52b6b276b8a5b2a5a065b864b764b06473547154b593a0839053867263726072a352b05276327532a27182717321b490a45095408430a2b6847686a5b2a5b365a065b06471547054b593a0839053b043867263726072a352853275328032a781a671a27182717321b49095406120b365b065b064735471547054b593905363726072b36276327532a7817321b490435095408530a475a265b264b0647354715470549053b49264726372b06263526152605275328032405142317321532143509250325095405210 box27773_14_gram25_run0_eq (run_from_eq row27773Orientation.signs 32 55 0x21a8a2b6b276b2a5a685a265a165a6b486b4b7648672615276328271a4b0b490a450a64085ba52b6b276b8a5b2a5a065b864b764b06473547154b593a0839053867263726072a352b05276327532a27182717321b490a45095408430a2b6847686a5b2a5b365a065b06471547054b593a0839053b043867263726072a352853275328032a781a671a27182717321b49095406120b365b065b064735471547054b593905363726072b36276327532 box27773_14_gram25_run32_eq (run_from_eq row27773Orientation.signs 32 23 0x21a8a2b6b276b2a5a685a265a165a6b486b4b7648672615276328271a4b0b490a450a64085ba52b6b276b8a5b2a5a065b864b764b06473547154b593a0839053867263726072a352b05276327532a27182717321b490a45095408430a2b6847686a5b2a5b365a065b06471547054 box27773_14_gram25_run64_eq (box27773_14_gram25_run96_eq)))

def box27773_14_gram25 : Tree 12 := .close 119 0x21a8a2b6b276b2a5a685a265a165a6b486b4b7648672615276328271a4b0b490a450a64085ba52b6b276b8a5b2a5a065b864b764b06473547154b593a0839053867263726072a352b05276327532a27182717321b490a45095408430a2b6847686a5b2a5b365a065b06471547054b593a0839053b043867263726072a352853275328032a781a671a27182717321b49095406120b365b065b064735471547054b593905363726072b36276327532a7817321b490435095408530a475a265b264b0647354715470549053b49264726372b06263526152605275328032405142317321532143509250325095405210
private theorem box27773_14_gram25_checked : box27773_14_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram25_run (by decide +kernel)

private def box27773_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram24_right.bind (run row27773Orientation.signs 11 0x9540a69590539650954090539540b264405142314350))).map Grid.toRows)
private def box27773_14_gram26_run0 : Option (Grid 12) := box27773_14_gram26_run0Rows.map Grid.ofRows
private theorem box27773_14_gram26_run0_eq : (box27773_14_gram24_right.bind (run row27773Orientation.signs 11 0x9540a69590539650954090539540b264405142314350)) = box27773_14_gram26_run0 := by decide +kernel

private theorem box27773_14_gram26_run : box27773_14_gram24_right.bind (run row27773Orientation.signs 11 0x9540a69590539650954090539540b264405142314350) = box27773_14_gram26_run0 :=
  box27773_14_gram26_run0_eq

private def box27773_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram26_run0 0 0 1 2 (68563656368651) false).map Grid.toRows)
private def box27773_14_gram26_left : Option (Grid 12) := box27773_14_gram26_leftRows.map Grid.ofRows
private theorem box27773_14_gram26_left_eq : splitChild? row27773Orientation.signs box27773_14_gram26_run0 0 0 1 2 (68563656368651) false = box27773_14_gram26_left := by decide +kernel

private def box27773_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram26_run0 0 0 1 2 (68563656368651) true).map Grid.toRows)
private def box27773_14_gram26_right : Option (Grid 12) := box27773_14_gram26_rightRows.map Grid.ofRows
private theorem box27773_14_gram26_right_eq : splitChild? row27773Orientation.signs box27773_14_gram26_run0 0 0 1 2 (68563656368651) true = box27773_14_gram26_right := by decide +kernel

private def box27773_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram26_left.bind (run row27773Orientation.signs 32 0x52ba52b6b276b2a5b764b593a283a3527632a321b4909540a2b6b276b2a5b365b764b064b5939053b0436372607276328271a62173217021b49095406120b365b0647154b593b04363726072b36276327532a281827173217021b4904350a265b264b06471549053b49264726372b0626352615260427532425173215321925052103210))).map Grid.toRows)
private def box27773_14_gram27_run0 : Option (Grid 12) := box27773_14_gram27_run0Rows.map Grid.ofRows
private theorem box27773_14_gram27_run0_eq : (box27773_14_gram26_left.bind (run row27773Orientation.signs 32 0x52ba52b6b276b2a5b764b593a283a3527632a321b4909540a2b6b276b2a5b365b764b064b5939053b0436372607276328271a62173217021b49095406120b365b0647154b593b04363726072b36276327532a281827173217021b4904350a265b264b06471549053b49264726372b0626352615260427532425173215321925052103210)) = box27773_14_gram27_run0 := by decide +kernel

private def box27773_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram27_run0.bind (run row27773Orientation.signs 32 0x52ba52b6b276b2a5b764b593a283a3527632a321b4909540a2b6b276b2a5b365b764b064b5939053b0436372607276328271a62173217021b49095406120b365b0647154))).map Grid.toRows)
private def box27773_14_gram27_run32 : Option (Grid 12) := box27773_14_gram27_run32Rows.map Grid.ofRows
private theorem box27773_14_gram27_run32_eq : (box27773_14_gram27_run0.bind (run row27773Orientation.signs 32 0x52ba52b6b276b2a5b764b593a283a3527632a321b4909540a2b6b276b2a5b365b764b064b5939053b0436372607276328271a62173217021b49095406120b365b0647154)) = box27773_14_gram27_run32 := by decide +kernel

private def box27773_14_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram27_run32.bind (run row27773Orientation.signs 2 0x52ba52b6))).map Grid.toRows)
private def box27773_14_gram27_run64 : Option (Grid 12) := box27773_14_gram27_run64Rows.map Grid.ofRows
private theorem box27773_14_gram27_run64_eq : (box27773_14_gram27_run32.bind (run row27773Orientation.signs 2 0x52ba52b6)) = box27773_14_gram27_run64 := by decide +kernel

private theorem box27773_14_gram27_run : box27773_14_gram26_left.bind (run row27773Orientation.signs 66 0x52ba52b6b276b2a5b764b593a283a3527632a321b4909540a2b6b276b2a5b365b764b064b5939053b0436372607276328271a62173217021b49095406120b365b0647154b593b04363726072b36276327532a281827173217021b4904350a265b264b06471549053b49264726372b0626352615260427532425173215321925052103210) = box27773_14_gram27_run64 :=
  run_from_eq row27773Orientation.signs 32 34 0x52ba52b6b276b2a5b764b593a283a3527632a321b4909540a2b6b276b2a5b365b764b064b5939053b0436372607276328271a62173217021b49095406120b365b0647154b593b04363726072b36276327532a281827173217021b4904350a265b264b06471549053b49264726372b0626352615260427532425173215321925052103210 box27773_14_gram27_run0_eq (run_from_eq row27773Orientation.signs 32 2 0x52ba52b6b276b2a5b764b593a283a3527632a321b4909540a2b6b276b2a5b365b764b064b5939053b0436372607276328271a62173217021b49095406120b365b0647154 box27773_14_gram27_run32_eq (box27773_14_gram27_run64_eq))

def box27773_14_gram27 : Tree 12 := .close 66 0x52ba52b6b276b2a5b764b593a283a3527632a321b4909540a2b6b276b2a5b365b764b064b5939053b0436372607276328271a62173217021b49095406120b365b0647154b593b04363726072b36276327532a281827173217021b4904350a265b264b06471549053b49264726372b0626352615260427532425173215321925052103210
private theorem box27773_14_gram27_checked : box27773_14_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram27_run (by decide +kernel)

private def box27773_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram26_right.bind (run row27773Orientation.signs 32 0xb2a5b265a265b593a283b562b362a352635253219540a2b652b6b2a5b265a265b593a2839053a3528271a621a3219540b365a2657154b5939053b362635261527532a28182717321532152103210))).map Grid.toRows)
private def box27773_14_gram28_run0 : Option (Grid 12) := box27773_14_gram28_run0Rows.map Grid.ofRows
private theorem box27773_14_gram28_run0_eq : (box27773_14_gram26_right.bind (run row27773Orientation.signs 32 0xb2a5b265a265b593a283b562b362a352635253219540a2b652b6b2a5b265a265b593a2839053a3528271a621a3219540b365a2657154b5939053b362635261527532a28182717321532152103210)) = box27773_14_gram28_run0 := by decide +kernel

private def box27773_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram28_run0.bind (run row27773Orientation.signs 7 0xb2a5b265a265b593a283b562b362))).map Grid.toRows)
private def box27773_14_gram28_run32 : Option (Grid 12) := box27773_14_gram28_run32Rows.map Grid.ofRows
private theorem box27773_14_gram28_run32_eq : (box27773_14_gram28_run0.bind (run row27773Orientation.signs 7 0xb2a5b265a265b593a283b562b362)) = box27773_14_gram28_run32 := by decide +kernel

private theorem box27773_14_gram28_run : box27773_14_gram26_right.bind (run row27773Orientation.signs 39 0xb2a5b265a265b593a283b562b362a352635253219540a2b652b6b2a5b265a265b593a2839053a3528271a621a3219540b365a2657154b5939053b362635261527532a28182717321532152103210) = box27773_14_gram28_run32 :=
  run_from_eq row27773Orientation.signs 32 7 0xb2a5b265a265b593a283b562b362a352635253219540a2b652b6b2a5b265a265b593a2839053a3528271a621a3219540b365a2657154b5939053b362635261527532a28182717321532152103210 box27773_14_gram28_run0_eq (box27773_14_gram28_run32_eq)

def box27773_14_gram28 : Tree 12 := .close 39 0xb2a5b265a265b593a283b562b362a352635253219540a2b652b6b2a5b265a265b593a2839053a3528271a621a3219540b365a2657154b5939053b362635261527532a28182717321532152103210
private theorem box27773_14_gram28_checked : box27773_14_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram28_run (by decide +kernel)

def box27773_14_gram26 : Tree 12 := .split 11 0x9540a69590539650954090539540b264405142314350 1 2 (68563656368651) box27773_14_gram27 box27773_14_gram28
private theorem box27773_14_gram26_checked : box27773_14_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram26_run box27773_14_gram26_left_eq box27773_14_gram26_right_eq box27773_14_gram27_checked box27773_14_gram28_checked

def box27773_14_gram24 : Tree 12 := .split 19 0x925390539540905360727021954071549053a287b26475328271435142517321532152103210 0 5 (87908738490621) box27773_14_gram25 box27773_14_gram26
private theorem box27773_14_gram24_checked : box27773_14_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram24_run box27773_14_gram24_left_eq box27773_14_gram24_right_eq box27773_14_gram25_checked box27773_14_gram26_checked

private def box27773_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram23_right.bind (run row27773Orientation.signs 5 0xa281a287827182313210))).map Grid.toRows)
private def box27773_14_gram29_run0 : Option (Grid 12) := box27773_14_gram29_run0Rows.map Grid.ofRows
private theorem box27773_14_gram29_run0_eq : (box27773_14_gram23_right.bind (run row27773Orientation.signs 5 0xa281a287827182313210)) = box27773_14_gram29_run0 := by decide +kernel

private theorem box27773_14_gram29_run : box27773_14_gram23_right.bind (run row27773Orientation.signs 5 0xa281a287827182313210) = box27773_14_gram29_run0 :=
  box27773_14_gram29_run0_eq

private def box27773_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram29_run0 0 0 0 5 (87908738490621) false).map Grid.toRows)
private def box27773_14_gram29_left : Option (Grid 12) := box27773_14_gram29_leftRows.map Grid.ofRows
private theorem box27773_14_gram29_left_eq : splitChild? row27773Orientation.signs box27773_14_gram29_run0 0 0 0 5 (87908738490621) false = box27773_14_gram29_left := by decide +kernel

private def box27773_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram29_run0 0 0 0 5 (87908738490621) true).map Grid.toRows)
private def box27773_14_gram29_right : Option (Grid 12) := box27773_14_gram29_rightRows.map Grid.ofRows
private theorem box27773_14_gram29_right_eq : splitChild? row27773Orientation.signs box27773_14_gram29_run0 0 0 0 5 (87908738490621) true = box27773_14_gram29_right := by decide +kernel

private def box27773_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram29_left.bind (run row27773Orientation.signs 32 0xa450a083a352a321a265a065b792a781a62195409253905360728132613280329540a475a265b26471547054975390536372635261527532a281405182314231732143503250954053105210))).map Grid.toRows)
private def box27773_14_gram30_run0 : Option (Grid 12) := box27773_14_gram30_run0Rows.map Grid.ofRows
private theorem box27773_14_gram30_run0_eq : (box27773_14_gram29_left.bind (run row27773Orientation.signs 32 0xa450a083a352a321a265a065b792a781a62195409253905360728132613280329540a475a265b26471547054975390536372635261527532a281405182314231732143503250954053105210)) = box27773_14_gram30_run0 := by decide +kernel

private def box27773_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram30_run0.bind (run row27773Orientation.signs 6 0xa450a083a352a321a265a065))).map Grid.toRows)
private def box27773_14_gram30_run32 : Option (Grid 12) := box27773_14_gram30_run32Rows.map Grid.ofRows
private theorem box27773_14_gram30_run32_eq : (box27773_14_gram30_run0.bind (run row27773Orientation.signs 6 0xa450a083a352a321a265a065)) = box27773_14_gram30_run32 := by decide +kernel

private theorem box27773_14_gram30_run : box27773_14_gram29_left.bind (run row27773Orientation.signs 38 0xa450a083a352a321a265a065b792a781a62195409253905360728132613280329540a475a265b26471547054975390536372635261527532a281405182314231732143503250954053105210) = box27773_14_gram30_run32 :=
  run_from_eq row27773Orientation.signs 32 6 0xa450a083a352a321a265a065b792a781a62195409253905360728132613280329540a475a265b26471547054975390536372635261527532a281405182314231732143503250954053105210 box27773_14_gram30_run0_eq (box27773_14_gram30_run32_eq)

private def box27773_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram30_run32 0 0 1 2 (84477774012628) false).map Grid.toRows)
private def box27773_14_gram30_left : Option (Grid 12) := box27773_14_gram30_leftRows.map Grid.ofRows
private theorem box27773_14_gram30_left_eq : splitChild? row27773Orientation.signs box27773_14_gram30_run32 0 0 1 2 (84477774012628) false = box27773_14_gram30_left := by decide +kernel

private def box27773_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram30_run32 0 0 1 2 (84477774012628) true).map Grid.toRows)
private def box27773_14_gram30_right : Option (Grid 12) := box27773_14_gram30_rightRows.map Grid.ofRows
private theorem box27773_14_gram30_right_eq : splitChild? row27773Orientation.signs box27773_14_gram30_run32 0 0 1 2 (84477774012628) true = box27773_14_gram30_right := by decide +kernel

private def box27773_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram30_left.bind (run row27773Orientation.signs 32 0xb2a5b265a265a6b4b593a2836472b562b362a35263524251a4b0b490a4509540a2b652b6b2a5b265b065b593a283a0839053b362a352b052a321a650a6409540b2a5a265a065b593a283a083905363726072b362a3527632a2818271a3217021a6409540a265a065b2647154a083905363726072a352635260427632753281324251a321732153217021a64052103210))).map Grid.toRows)
private def box27773_14_gram31_run0 : Option (Grid 12) := box27773_14_gram31_run0Rows.map Grid.ofRows
private theorem box27773_14_gram31_run0_eq : (box27773_14_gram30_left.bind (run row27773Orientation.signs 32 0xb2a5b265a265a6b4b593a2836472b562b362a35263524251a4b0b490a4509540a2b652b6b2a5b265b065b593a283a0839053b362a352b052a321a650a6409540b2a5a265a065b593a283a083905363726072b362a3527632a2818271a3217021a6409540a265a065b2647154a083905363726072a352635260427632753281324251a321732153217021a64052103210)) = box27773_14_gram31_run0 := by decide +kernel

private def box27773_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram31_run0.bind (run row27773Orientation.signs 32 0xb2a5b265a265a6b4b593a2836472b562b362a35263524251a4b0b490a4509540a2b652b6b2a5b265b065b593a283a0839053b362a352b052a321a650a6409540b2a5a265a065b593a283a08390536372))).map Grid.toRows)
private def box27773_14_gram31_run32 : Option (Grid 12) := box27773_14_gram31_run32Rows.map Grid.ofRows
private theorem box27773_14_gram31_run32_eq : (box27773_14_gram31_run0.bind (run row27773Orientation.signs 32 0xb2a5b265a265a6b4b593a2836472b562b362a35263524251a4b0b490a4509540a2b652b6b2a5b265b065b593a283a0839053b362a352b052a321a650a6409540b2a5a265a065b593a283a08390536372)) = box27773_14_gram31_run32 := by decide +kernel

private def box27773_14_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram31_run32.bind (run row27773Orientation.signs 8 0xb2a5b265a265a6b4b593a2836472b562))).map Grid.toRows)
private def box27773_14_gram31_run64 : Option (Grid 12) := box27773_14_gram31_run64Rows.map Grid.ofRows
private theorem box27773_14_gram31_run64_eq : (box27773_14_gram31_run32.bind (run row27773Orientation.signs 8 0xb2a5b265a265a6b4b593a2836472b562)) = box27773_14_gram31_run64 := by decide +kernel

private theorem box27773_14_gram31_run : box27773_14_gram30_left.bind (run row27773Orientation.signs 72 0xb2a5b265a265a6b4b593a2836472b562b362a35263524251a4b0b490a4509540a2b652b6b2a5b265b065b593a283a0839053b362a352b052a321a650a6409540b2a5a265a065b593a283a083905363726072b362a3527632a2818271a3217021a6409540a265a065b2647154a083905363726072a352635260427632753281324251a321732153217021a64052103210) = box27773_14_gram31_run64 :=
  run_from_eq row27773Orientation.signs 32 40 0xb2a5b265a265a6b4b593a2836472b562b362a35263524251a4b0b490a4509540a2b652b6b2a5b265b065b593a283a0839053b362a352b052a321a650a6409540b2a5a265a065b593a283a083905363726072b362a3527632a2818271a3217021a6409540a265a065b2647154a083905363726072a352635260427632753281324251a321732153217021a64052103210 box27773_14_gram31_run0_eq (run_from_eq row27773Orientation.signs 32 8 0xb2a5b265a265a6b4b593a2836472b562b362a35263524251a4b0b490a4509540a2b652b6b2a5b265b065b593a283a0839053b362a352b052a321a650a6409540b2a5a265a065b593a283a08390536372 box27773_14_gram31_run32_eq (box27773_14_gram31_run64_eq))

def box27773_14_gram31 : Tree 12 := .close 72 0xb2a5b265a265a6b4b593a2836472b562b362a35263524251a4b0b490a4509540a2b652b6b2a5b265b065b593a283a0839053b362a352b052a321a650a6409540b2a5a265a065b593a283a083905363726072b362a3527632a2818271a3217021a6409540a265a065b2647154a083905363726072a352635260427632753281324251a321732153217021a64052103210
private theorem box27773_14_gram31_checked : box27773_14_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram31_run (by decide +kernel)

private def box27773_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram30_right.bind (run row27773Orientation.signs 32 0x92baa2b9a9b692b6b296b2a5a26596b4b593a2839253b362a352a321b490a950a650965064506350a6409540b37660a5a265a065b264b064a283a083a6739053b492b062a3526352605260427632a28142518231a3217321532152103210))).map Grid.toRows)
private def box27773_14_gram32_run0 : Option (Grid 12) := box27773_14_gram32_run0Rows.map Grid.ofRows
private theorem box27773_14_gram32_run0_eq : (box27773_14_gram30_right.bind (run row27773Orientation.signs 32 0x92baa2b9a9b692b6b296b2a5a26596b4b593a2839253b362a352a321b490a950a650965064506350a6409540b37660a5a265a065b264b064a283a083a6739053b492b062a3526352605260427632a28142518231a3217321532152103210)) = box27773_14_gram32_run0 := by decide +kernel

private def box27773_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram32_run0.bind (run row27773Orientation.signs 15 0x92baa2b9a9b692b6b296b2a5a26596b4b593a2839253b362a352a321b490))).map Grid.toRows)
private def box27773_14_gram32_run32 : Option (Grid 12) := box27773_14_gram32_run32Rows.map Grid.ofRows
private theorem box27773_14_gram32_run32_eq : (box27773_14_gram32_run0.bind (run row27773Orientation.signs 15 0x92baa2b9a9b692b6b296b2a5a26596b4b593a2839253b362a352a321b490)) = box27773_14_gram32_run32 := by decide +kernel

private theorem box27773_14_gram32_run : box27773_14_gram30_right.bind (run row27773Orientation.signs 47 0x92baa2b9a9b692b6b296b2a5a26596b4b593a2839253b362a352a321b490a950a650965064506350a6409540b37660a5a265a065b264b064a283a083a6739053b492b062a3526352605260427632a28142518231a3217321532152103210) = box27773_14_gram32_run32 :=
  run_from_eq row27773Orientation.signs 32 15 0x92baa2b9a9b692b6b296b2a5a26596b4b593a2839253b362a352a321b490a950a650965064506350a6409540b37660a5a265a065b264b064a283a083a6739053b492b062a3526352605260427632a28142518231a3217321532152103210 box27773_14_gram32_run0_eq (box27773_14_gram32_run32_eq)

def box27773_14_gram32 : Tree 12 := .close 47 0x92baa2b9a9b692b6b296b2a5a26596b4b593a2839253b362a352a321b490a950a650965064506350a6409540b37660a5a265a065b264b064a283a083a6739053b492b062a3526352605260427632a28142518231a3217321532152103210
private theorem box27773_14_gram32_checked : box27773_14_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram32_run (by decide +kernel)

def box27773_14_gram30 : Tree 12 := .split 38 0xa450a083a352a321a265a065b792a781a62195409253905360728132613280329540a475a265b26471547054975390536372635261527532a281405182314231732143503250954053105210 1 2 (84477774012628) box27773_14_gram31 box27773_14_gram32
private theorem box27773_14_gram30_checked : box27773_14_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram30_run box27773_14_gram30_left_eq box27773_14_gram30_right_eq box27773_14_gram31_checked box27773_14_gram32_checked

private def box27773_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram29_right.bind (run row27773Orientation.signs 25 0xb490b06490539540a2659053b492b062a621645092509540a265b26492539053615260526042425140514231435053105210))).map Grid.toRows)
private def box27773_14_gram33_run0 : Option (Grid 12) := box27773_14_gram33_run0Rows.map Grid.ofRows
private theorem box27773_14_gram33_run0_eq : (box27773_14_gram29_right.bind (run row27773Orientation.signs 25 0xb490b06490539540a2659053b492b062a621645092509540a265b26492539053615260526042425140514231435053105210)) = box27773_14_gram33_run0 := by decide +kernel

private theorem box27773_14_gram33_run : box27773_14_gram29_right.bind (run row27773Orientation.signs 25 0xb490b06490539540a2659053b492b062a621645092509540a265b26492539053615260526042425140514231435053105210) = box27773_14_gram33_run0 :=
  box27773_14_gram33_run0_eq

private def box27773_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram33_run0 0 0 1 2 (84477774012628) false).map Grid.toRows)
private def box27773_14_gram33_left : Option (Grid 12) := box27773_14_gram33_leftRows.map Grid.ofRows
private theorem box27773_14_gram33_left_eq : splitChild? row27773Orientation.signs box27773_14_gram33_run0 0 0 1 2 (84477774012628) false = box27773_14_gram33_left := by decide +kernel

private def box27773_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram33_run0 0 0 1 2 (84477774012628) true).map Grid.toRows)
private def box27773_14_gram33_right : Option (Grid 12) := box27773_14_gram33_rightRows.map Grid.ofRows
private theorem box27773_14_gram33_right_eq : splitChild? row27773Orientation.signs box27773_14_gram33_run0 0 0 1 2 (84477774012628) true = box27773_14_gram33_right := by decide +kernel

private def box27773_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram33_left.bind (run row27773Orientation.signs 32 0xa162a261a6b9a9b696b4a283a352a152a2818271a321b490a950a6509650954060a5a265a065b0647154a0839053a352a152615260526042753281328032a28142518231a621a3217321532152103210))).map Grid.toRows)
private def box27773_14_gram34_run0 : Option (Grid 12) := box27773_14_gram34_run0Rows.map Grid.ofRows
private theorem box27773_14_gram34_run0_eq : (box27773_14_gram33_left.bind (run row27773Orientation.signs 32 0xa162a261a6b9a9b696b4a283a352a152a2818271a321b490a950a6509650954060a5a265a065b0647154a0839053a352a152615260526042753281328032a28142518231a621a3217321532152103210)) = box27773_14_gram34_run0 := by decide +kernel

private def box27773_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram34_run0.bind (run row27773Orientation.signs 8 0xa162a261a6b9a9b696b4a283a352a152))).map Grid.toRows)
private def box27773_14_gram34_run32 : Option (Grid 12) := box27773_14_gram34_run32Rows.map Grid.ofRows
private theorem box27773_14_gram34_run32_eq : (box27773_14_gram34_run0.bind (run row27773Orientation.signs 8 0xa162a261a6b9a9b696b4a283a352a152)) = box27773_14_gram34_run32 := by decide +kernel

private theorem box27773_14_gram34_run : box27773_14_gram33_left.bind (run row27773Orientation.signs 40 0xa162a261a6b9a9b696b4a283a352a152a2818271a321b490a950a6509650954060a5a265a065b0647154a0839053a352a152615260526042753281328032a28142518231a621a3217321532152103210) = box27773_14_gram34_run32 :=
  run_from_eq row27773Orientation.signs 32 8 0xa162a261a6b9a9b696b4a283a352a152a2818271a321b490a950a6509650954060a5a265a065b0647154a0839053a352a152615260526042753281328032a28142518231a621a3217321532152103210 box27773_14_gram34_run0_eq (box27773_14_gram34_run32_eq)

def box27773_14_gram34 : Tree 12 := .close 40 0xa162a261a6b9a9b696b4a283a352a152a2818271a321b490a950a6509650954060a5a265a065b0647154a0839053a352a152615260526042753281328032a28142518231a621a3217321532152103210
private theorem box27773_14_gram34_checked : box27773_14_gram34.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram34_run (by decide +kernel)

private def box27773_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram33_right.bind (run row27773Orientation.signs 21 0xa6b9a9b696b4b490a950a6509650645060a5a065a083b062a35260528032a2818231a321532152103210))).map Grid.toRows)
private def box27773_14_gram35_run0 : Option (Grid 12) := box27773_14_gram35_run0Rows.map Grid.ofRows
private theorem box27773_14_gram35_run0_eq : (box27773_14_gram33_right.bind (run row27773Orientation.signs 21 0xa6b9a9b696b4b490a950a6509650645060a5a065a083b062a35260528032a2818231a321532152103210)) = box27773_14_gram35_run0 := by decide +kernel

private theorem box27773_14_gram35_run : box27773_14_gram33_right.bind (run row27773Orientation.signs 21 0xa6b9a9b696b4b490a950a6509650645060a5a065a083b062a35260528032a2818231a321532152103210) = box27773_14_gram35_run0 :=
  box27773_14_gram35_run0_eq

def box27773_14_gram35 : Tree 12 := .close 21 0xa6b9a9b696b4b490a950a6509650645060a5a065a083b062a35260528032a2818231a321532152103210
private theorem box27773_14_gram35_checked : box27773_14_gram35.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram35_run (by decide +kernel)

def box27773_14_gram33 : Tree 12 := .split 25 0xb490b06490539540a2659053b492b062a621645092509540a265b26492539053615260526042425140514231435053105210 1 2 (84477774012628) box27773_14_gram34 box27773_14_gram35
private theorem box27773_14_gram33_checked : box27773_14_gram33.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram33_run box27773_14_gram33_left_eq box27773_14_gram33_right_eq box27773_14_gram34_checked box27773_14_gram35_checked

def box27773_14_gram29 : Tree 12 := .split 5 0xa281a287827182313210 0 5 (87908738490621) box27773_14_gram30 box27773_14_gram33
private theorem box27773_14_gram29_checked : box27773_14_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram29_run box27773_14_gram29_left_eq box27773_14_gram29_right_eq box27773_14_gram30_checked box27773_14_gram33_checked

def box27773_14_gram23 : Tree 12 := .split 1 0x7032 1 2 (76520715190640) box27773_14_gram24 box27773_14_gram29
theorem box27773_14_gram23_checked : box27773_14_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram23_run box27773_14_gram23_left_eq box27773_14_gram23_right_eq box27773_14_gram24_checked box27773_14_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
