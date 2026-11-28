module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram870_right.bind (run row27686Orientation.signs 18 0x213032102130321021303210a273a37292302130a27332102130a3714371327187317031))).map Grid.toRows)
private def box27686_4_gram898_run0 : Option (Grid 12) := box27686_4_gram898_run0Rows.map Grid.ofRows
private theorem box27686_4_gram898_run0_eq : (box27686_4_gram870_right.bind (run row27686Orientation.signs 18 0x213032102130321021303210a273a37292302130a27332102130a3714371327187317031)) = box27686_4_gram898_run0 := by decide +kernel

private theorem box27686_4_gram898_run : box27686_4_gram870_right.bind (run row27686Orientation.signs 18 0x213032102130321021303210a273a37292302130a27332102130a3714371327187317031) = box27686_4_gram898_run0 :=
  box27686_4_gram898_run0_eq

private def box27686_4_gram898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram898_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram898_left : Option (Grid 12) := box27686_4_gram898_leftRows.map Grid.ofRows
private theorem box27686_4_gram898_left_eq : splitChild? row27686Orientation.signs box27686_4_gram898_run0 0 0 1 10 (86612758542120) false = box27686_4_gram898_left := by decide +kernel

private def box27686_4_gram898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram898_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram898_right : Option (Grid 12) := box27686_4_gram898_rightRows.map Grid.ofRows
private theorem box27686_4_gram898_right_eq : splitChild? row27686Orientation.signs box27686_4_gram898_run0 0 0 1 10 (86612758542120) true = box27686_4_gram898_right := by decide +kernel

private def box27686_4_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram898_left.bind (run row27686Orientation.signs 32 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b78173817081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1))).map Grid.toRows)
private def box27686_4_gram899_run0 : Option (Grid 12) := box27686_4_gram899_run0Rows.map Grid.ofRows
private theorem box27686_4_gram899_run0_eq : (box27686_4_gram898_left.bind (run row27686Orientation.signs 32 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b78173817081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1)) = box27686_4_gram899_run0 := by decide +kernel

private def box27686_4_gram899_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram899_run0.bind (run row27686Orientation.signs 13 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087))).map Grid.toRows)
private def box27686_4_gram899_run32 : Option (Grid 12) := box27686_4_gram899_run32Rows.map Grid.ofRows
private theorem box27686_4_gram899_run32_eq : (box27686_4_gram899_run0.bind (run row27686Orientation.signs 13 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087)) = box27686_4_gram899_run32 := by decide +kernel

private theorem box27686_4_gram899_run : box27686_4_gram898_left.bind (run row27686Orientation.signs 45 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b78173817081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1) = box27686_4_gram899_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b78173817081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1 box27686_4_gram899_run0_eq (box27686_4_gram899_run32_eq)

def box27686_4_gram899 : Tree 12 := .close 45 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b08381739043a07287a1b78173817081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1
private theorem box27686_4_gram899_checked : box27686_4_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram898_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram899_run (by decide +kernel)

private def box27686_4_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram898_right.bind (run row27686Orientation.signs 5 0xa0517083504387a175a1))).map Grid.toRows)
private def box27686_4_gram900_run0 : Option (Grid 12) := box27686_4_gram900_run0Rows.map Grid.ofRows
private theorem box27686_4_gram900_run0_eq : (box27686_4_gram898_right.bind (run row27686Orientation.signs 5 0xa0517083504387a175a1)) = box27686_4_gram900_run0 := by decide +kernel

private theorem box27686_4_gram900_run : box27686_4_gram898_right.bind (run row27686Orientation.signs 5 0xa0517083504387a175a1) = box27686_4_gram900_run0 :=
  box27686_4_gram900_run0_eq

private def box27686_4_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram900_run0 0 0 1 7 (-34236928158324) false).map Grid.toRows)
private def box27686_4_gram900_left : Option (Grid 12) := box27686_4_gram900_leftRows.map Grid.ofRows
private theorem box27686_4_gram900_left_eq : splitChild? row27686Orientation.signs box27686_4_gram900_run0 0 0 1 7 (-34236928158324) false = box27686_4_gram900_left := by decide +kernel

private def box27686_4_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram900_run0 0 0 1 7 (-34236928158324) true).map Grid.toRows)
private def box27686_4_gram900_right : Option (Grid 12) := box27686_4_gram900_rightRows.map Grid.ofRows
private theorem box27686_4_gram900_right_eq : splitChild? row27686Orientation.signs box27686_4_gram900_run0 0 0 1 7 (-34236928158324) true = box27686_4_gram900_right := by decide +kernel

private def box27686_4_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram900_left.bind (run row27686Orientation.signs 32 0xb197b785b175978391837183b792b182b762b562b162615287a17381b281827152719731923192a0a980978021808270984075a885a784a782a732a781a7b197a387a08791837183708381738073914387a175a198718571a471a2719731873175317031))).map Grid.toRows)
private def box27686_4_gram901_run0 : Option (Grid 12) := box27686_4_gram901_run0Rows.map Grid.ofRows
private theorem box27686_4_gram901_run0_eq : (box27686_4_gram900_left.bind (run row27686Orientation.signs 32 0xb197b785b175978391837183b792b182b762b562b162615287a17381b281827152719731923192a0a980978021808270984075a885a784a782a732a781a7b197a387a08791837183708381738073914387a175a198718571a471a2719731873175317031)) = box27686_4_gram901_run0 := by decide +kernel

private def box27686_4_gram901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram901_run0.bind (run row27686Orientation.signs 18 0xb197b785b175978391837183b792b182b762b562b162615287a17381b281827152719731))).map Grid.toRows)
private def box27686_4_gram901_run32 : Option (Grid 12) := box27686_4_gram901_run32Rows.map Grid.ofRows
private theorem box27686_4_gram901_run32_eq : (box27686_4_gram901_run0.bind (run row27686Orientation.signs 18 0xb197b785b175978391837183b792b182b762b562b162615287a17381b281827152719731)) = box27686_4_gram901_run32 := by decide +kernel

private theorem box27686_4_gram901_run : box27686_4_gram900_left.bind (run row27686Orientation.signs 50 0xb197b785b175978391837183b792b182b762b562b162615287a17381b281827152719731923192a0a980978021808270984075a885a784a782a732a781a7b197a387a08791837183708381738073914387a175a198718571a471a2719731873175317031) = box27686_4_gram901_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb197b785b175978391837183b792b182b762b562b162615287a17381b281827152719731923192a0a980978021808270984075a885a784a782a732a781a7b197a387a08791837183708381738073914387a175a198718571a471a2719731873175317031 box27686_4_gram901_run0_eq (box27686_4_gram901_run32_eq)

def box27686_4_gram901 : Tree 12 := .close 50 0xb197b785b175978391837183b792b182b762b562b162615287a17381b281827152719731923192a0a980978021808270984075a885a784a782a732a781a7b197a387a08791837183708381738073914387a175a198718571a471a2719731873175317031
private theorem box27686_4_gram901_checked : box27686_4_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram900_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram901_run (by decide +kernel)

private def box27686_4_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram900_right.bind (run row27686Orientation.signs 32 0x21a72186617582a3867387a2a372635252a1a2718271523187217621a3216321823021306320321032a721a761a576a2a271a621a32121306120321021a760727081a2712130321032a721a78173807375a1a371a27187317031))).map Grid.toRows)
private def box27686_4_gram902_run0 : Option (Grid 12) := box27686_4_gram902_run0Rows.map Grid.ofRows
private theorem box27686_4_gram902_run0_eq : (box27686_4_gram900_right.bind (run row27686Orientation.signs 32 0x21a72186617582a3867387a2a372635252a1a2718271523187217621a3216321823021306320321032a721a761a576a2a271a621a32121306120321021a760727081a2712130321032a721a78173807375a1a371a27187317031)) = box27686_4_gram902_run0 := by decide +kernel

private def box27686_4_gram902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram902_run0.bind (run row27686Orientation.signs 13 0x21a72186617582a3867387a2a372635252a1a271827152318721))).map Grid.toRows)
private def box27686_4_gram902_run32 : Option (Grid 12) := box27686_4_gram902_run32Rows.map Grid.ofRows
private theorem box27686_4_gram902_run32_eq : (box27686_4_gram902_run0.bind (run row27686Orientation.signs 13 0x21a72186617582a3867387a2a372635252a1a271827152318721)) = box27686_4_gram902_run32 := by decide +kernel

private theorem box27686_4_gram902_run : box27686_4_gram900_right.bind (run row27686Orientation.signs 45 0x21a72186617582a3867387a2a372635252a1a2718271523187217621a3216321823021306320321032a721a761a576a2a271a621a32121306120321021a760727081a2712130321032a721a78173807375a1a371a27187317031) = box27686_4_gram902_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x21a72186617582a3867387a2a372635252a1a2718271523187217621a3216321823021306320321032a721a761a576a2a271a621a32121306120321021a760727081a2712130321032a721a78173807375a1a371a27187317031 box27686_4_gram902_run0_eq (box27686_4_gram902_run32_eq)

def box27686_4_gram902 : Tree 12 := .close 45 0x21a72186617582a3867387a2a372635252a1a2718271523187217621a3216321823021306320321032a721a761a576a2a271a621a32121306120321021a760727081a2712130321032a721a78173807375a1a371a27187317031
private theorem box27686_4_gram902_checked : box27686_4_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram900_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram902_run (by decide +kernel)

def box27686_4_gram900 : Tree 12 := .split 5 0xa0517083504387a175a1 1 7 (-34236928158324) box27686_4_gram901 box27686_4_gram902
private theorem box27686_4_gram900_checked : box27686_4_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram898_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram900_run box27686_4_gram900_left_eq box27686_4_gram900_right_eq box27686_4_gram901_checked box27686_4_gram902_checked

def box27686_4_gram898 : Tree 12 := .split 18 0x213032102130321021303210a273a37292302130a27332102130a3714371327187317031 1 10 (86612758542120) box27686_4_gram899 box27686_4_gram900
theorem box27686_4_gram898_checked : box27686_4_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram870_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram898_run box27686_4_gram898_left_eq box27686_4_gram898_right_eq box27686_4_gram899_checked box27686_4_gram900_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
