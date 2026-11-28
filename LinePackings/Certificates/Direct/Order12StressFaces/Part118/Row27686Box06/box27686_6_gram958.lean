module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram930_right.bind (run row27686Orientation.signs 12 0x2130321021303210a2732130321092302130327187317031))).map Grid.toRows)
private def box27686_6_gram958_run0 : Option (Grid 12) := box27686_6_gram958_run0Rows.map Grid.ofRows
private theorem box27686_6_gram958_run0_eq : (box27686_6_gram930_right.bind (run row27686Orientation.signs 12 0x2130321021303210a2732130321092302130327187317031)) = box27686_6_gram958_run0 := by decide +kernel

private theorem box27686_6_gram958_run : box27686_6_gram930_right.bind (run row27686Orientation.signs 12 0x2130321021303210a2732130321092302130327187317031) = box27686_6_gram958_run0 :=
  box27686_6_gram958_run0_eq

private def box27686_6_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram958_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram958_left : Option (Grid 12) := box27686_6_gram958_leftRows.map Grid.ofRows
private theorem box27686_6_gram958_left_eq : splitChild? row27686Orientation.signs box27686_6_gram958_run0 0 0 1 10 (87423006527693) false = box27686_6_gram958_left := by decide +kernel

private def box27686_6_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram958_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram958_right : Option (Grid 12) := box27686_6_gram958_rightRows.map Grid.ofRows
private theorem box27686_6_gram958_right_eq : splitChild? row27686Orientation.signs box27686_6_gram958_run0 0 0 1 10 (87423006527693) true = box27686_6_gram958_right := by decide +kernel

private def box27686_6_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram958_left.bind (run row27686Orientation.signs 32 0x907397b2b781b281827192a0a980b1802180b09882a7b197a08791837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a0879174b78397837183708384738173a073807387a1))).map Grid.toRows)
private def box27686_6_gram959_run0 : Option (Grid 12) := box27686_6_gram959_run0Rows.map Grid.ofRows
private theorem box27686_6_gram959_run0_eq : (box27686_6_gram958_left.bind (run row27686Orientation.signs 32 0x907397b2b781b281827192a0a980b1802180b09882a7b197a08791837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a0879174b78397837183708384738173a073807387a1)) = box27686_6_gram959_run0 := by decide +kernel

private def box27686_6_gram959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram959_run0.bind (run row27686Orientation.signs 12 0x907397b2b781b281827192a0a980b1802180b09882a7b197))).map Grid.toRows)
private def box27686_6_gram959_run32 : Option (Grid 12) := box27686_6_gram959_run32Rows.map Grid.ofRows
private theorem box27686_6_gram959_run32_eq : (box27686_6_gram959_run0.bind (run row27686Orientation.signs 12 0x907397b2b781b281827192a0a980b1802180b09882a7b197)) = box27686_6_gram959_run32 := by decide +kernel

private theorem box27686_6_gram959_run : box27686_6_gram958_left.bind (run row27686Orientation.signs 44 0x907397b2b781b281827192a0a980b1802180b09882a7b197a08791837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a0879174b78397837183708384738173a073807387a1) = box27686_6_gram959_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x907397b2b781b281827192a0a980b1802180b09882a7b197a08791837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a0879174b78397837183708384738173a073807387a1 box27686_6_gram959_run0_eq (box27686_6_gram959_run32_eq)

def box27686_6_gram959 : Tree 12 := .close 44 0x907397b2b781b281827192a0a980b1802180b09882a7b197a08791837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a0879174b78397837183708384738173a073807387a1
private theorem box27686_6_gram959_checked : box27686_6_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram958_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram959_run (by decide +kernel)

private def box27686_6_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram958_right.bind (run row27686Orientation.signs 12 0x84909840a051504384a743a770838073a37287a154a1a471))).map Grid.toRows)
private def box27686_6_gram960_run0 : Option (Grid 12) := box27686_6_gram960_run0Rows.map Grid.ofRows
private theorem box27686_6_gram960_run0_eq : (box27686_6_gram958_right.bind (run row27686Orientation.signs 12 0x84909840a051504384a743a770838073a37287a154a1a471)) = box27686_6_gram960_run0 := by decide +kernel

private theorem box27686_6_gram960_run : box27686_6_gram958_right.bind (run row27686Orientation.signs 12 0x84909840a051504384a743a770838073a37287a154a1a471) = box27686_6_gram960_run0 :=
  box27686_6_gram960_run0_eq

private def box27686_6_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram960_run0 0 0 1 7 (-34860806256535) false).map Grid.toRows)
private def box27686_6_gram960_left : Option (Grid 12) := box27686_6_gram960_leftRows.map Grid.ofRows
private theorem box27686_6_gram960_left_eq : splitChild? row27686Orientation.signs box27686_6_gram960_run0 0 0 1 7 (-34860806256535) false = box27686_6_gram960_left := by decide +kernel

private def box27686_6_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram960_run0 0 0 1 7 (-34860806256535) true).map Grid.toRows)
private def box27686_6_gram960_right : Option (Grid 12) := box27686_6_gram960_rightRows.map Grid.ofRows
private theorem box27686_6_gram960_right_eq : splitChild? row27686Orientation.signs box27686_6_gram960_run0 0 0 1 7 (-34860806256535) true = box27686_6_gram960_right := by decide +kernel

private def box27686_6_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram960_left.bind (run row27686Orientation.signs 32 0x21b882a781a7b197b785978391837183b792b762b562b162615287a175a17381b28185718271527197318731923192a0a980978021808270984085a784a782a732a781a7a387a087b19391837183708381738073914387a175a1a4714371a271873175317031))).map Grid.toRows)
private def box27686_6_gram961_run0 : Option (Grid 12) := box27686_6_gram961_run0Rows.map Grid.ofRows
private theorem box27686_6_gram961_run0_eq : (box27686_6_gram960_left.bind (run row27686Orientation.signs 32 0x21b882a781a7b197b785978391837183b792b762b562b162615287a175a17381b28185718271527197318731923192a0a980978021808270984085a784a782a732a781a7a387a087b19391837183708381738073914387a175a1a4714371a271873175317031)) = box27686_6_gram961_run0 := by decide +kernel

private def box27686_6_gram961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram961_run0.bind (run row27686Orientation.signs 19 0x21b882a781a7b197b785978391837183b792b762b562b162615287a175a17381b28185718271))).map Grid.toRows)
private def box27686_6_gram961_run32 : Option (Grid 12) := box27686_6_gram961_run32Rows.map Grid.ofRows
private theorem box27686_6_gram961_run32_eq : (box27686_6_gram961_run0.bind (run row27686Orientation.signs 19 0x21b882a781a7b197b785978391837183b792b762b562b162615287a175a17381b28185718271)) = box27686_6_gram961_run32 := by decide +kernel

private theorem box27686_6_gram961_run : box27686_6_gram960_left.bind (run row27686Orientation.signs 51 0x21b882a781a7b197b785978391837183b792b762b562b162615287a175a17381b28185718271527197318731923192a0a980978021808270984085a784a782a732a781a7a387a087b19391837183708381738073914387a175a1a4714371a271873175317031) = box27686_6_gram961_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x21b882a781a7b197b785978391837183b792b762b562b162615287a175a17381b28185718271527197318731923192a0a980978021808270984085a784a782a732a781a7a387a087b19391837183708381738073914387a175a1a4714371a271873175317031 box27686_6_gram961_run0_eq (box27686_6_gram961_run32_eq)

def box27686_6_gram961 : Tree 12 := .close 51 0x21b882a781a7b197b785978391837183b792b762b562b162615287a175a17381b28185718271527197318731923192a0a980978021808270984085a784a782a732a781a7a387a087b19391837183708381738073914387a175a1a4714371a271873175317031
private theorem box27686_6_gram961_checked : box27686_6_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram960_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram961_run (by decide +kernel)

private def box27686_6_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram960_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a3867387a2a372635252a1a9719571a271827152317621a321632182302130321032a721a761a5a98376a29871a271a621a321213063206120321021a760727081a2712130321032a721a78073914375a1a3714371a271973187317031))).map Grid.toRows)
private def box27686_6_gram962_run0 : Option (Grid 12) := box27686_6_gram962_run0Rows.map Grid.ofRows
private theorem box27686_6_gram962_run0_eq : (box27686_6_gram960_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598a3867387a2a372635252a1a9719571a271827152317621a321632182302130321032a721a761a5a98376a29871a271a621a321213063206120321021a760727081a2712130321032a721a78073914375a1a3714371a271973187317031)) = box27686_6_gram962_run0 := by decide +kernel

private def box27686_6_gram962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram962_run0.bind (run row27686Orientation.signs 19 0x86b996b898b6967598a3867387a2a372635252a1a9719571a271827152317621a32163218230))).map Grid.toRows)
private def box27686_6_gram962_run32 : Option (Grid 12) := box27686_6_gram962_run32Rows.map Grid.ofRows
private theorem box27686_6_gram962_run32_eq : (box27686_6_gram962_run0.bind (run row27686Orientation.signs 19 0x86b996b898b6967598a3867387a2a372635252a1a9719571a271827152317621a32163218230)) = box27686_6_gram962_run32 := by decide +kernel

private theorem box27686_6_gram962_run : box27686_6_gram960_right.bind (run row27686Orientation.signs 51 0x86b996b898b6967598a3867387a2a372635252a1a9719571a271827152317621a321632182302130321032a721a761a5a98376a29871a271a621a321213063206120321021a760727081a2712130321032a721a78073914375a1a3714371a271973187317031) = box27686_6_gram962_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x86b996b898b6967598a3867387a2a372635252a1a9719571a271827152317621a321632182302130321032a721a761a5a98376a29871a271a621a321213063206120321021a760727081a2712130321032a721a78073914375a1a3714371a271973187317031 box27686_6_gram962_run0_eq (box27686_6_gram962_run32_eq)

def box27686_6_gram962 : Tree 12 := .close 51 0x86b996b898b6967598a3867387a2a372635252a1a9719571a271827152317621a321632182302130321032a721a761a5a98376a29871a271a621a321213063206120321021a760727081a2712130321032a721a78073914375a1a3714371a271973187317031
private theorem box27686_6_gram962_checked : box27686_6_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram960_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram962_run (by decide +kernel)

def box27686_6_gram960 : Tree 12 := .split 12 0x84909840a051504384a743a770838073a37287a154a1a471 1 7 (-34860806256535) box27686_6_gram961 box27686_6_gram962
private theorem box27686_6_gram960_checked : box27686_6_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram958_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram960_run box27686_6_gram960_left_eq box27686_6_gram960_right_eq box27686_6_gram961_checked box27686_6_gram962_checked

def box27686_6_gram958 : Tree 12 := .split 12 0x2130321021303210a2732130321092302130327187317031 1 10 (87423006527693) box27686_6_gram959 box27686_6_gram960
theorem box27686_6_gram958_checked : box27686_6_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram930_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram958_run box27686_6_gram958_left_eq box27686_6_gram958_right_eq box27686_6_gram959_checked box27686_6_gram960_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
