module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram918_right.bind (run row27686Orientation.signs 12 0x21303210a273923021303210213032102130327187317031))).map Grid.toRows)
private def box27686_5_gram946_run0 : Option (Grid 12) := box27686_5_gram946_run0Rows.map Grid.ofRows
private theorem box27686_5_gram946_run0_eq : (box27686_5_gram918_right.bind (run row27686Orientation.signs 12 0x21303210a273923021303210213032102130327187317031)) = box27686_5_gram946_run0 := by decide +kernel

private theorem box27686_5_gram946_run : box27686_5_gram918_right.bind (run row27686Orientation.signs 12 0x21303210a273923021303210213032102130327187317031) = box27686_5_gram946_run0 :=
  box27686_5_gram946_run0_eq

private def box27686_5_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram946_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram946_left : Option (Grid 12) := box27686_5_gram946_leftRows.map Grid.ofRows
private theorem box27686_5_gram946_left_eq : splitChild? row27686Orientation.signs box27686_5_gram946_run0 0 0 1 10 (87017731008459) false = box27686_5_gram946_left := by decide +kernel

private def box27686_5_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram946_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram946_right : Option (Grid 12) := box27686_5_gram946_rightRows.map Grid.ofRows
private theorem box27686_5_gram946_right_eq : splitChild? row27686Orientation.signs box27686_5_gram946_run0 0 0 1 10 (87017731008459) true = box27686_5_gram946_right := by decide +kernel

private def box27686_5_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram946_left.bind (run row27686Orientation.signs 32 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1))).map Grid.toRows)
private def box27686_5_gram947_run0 : Option (Grid 12) := box27686_5_gram947_run0Rows.map Grid.ofRows
private theorem box27686_5_gram947_run0_eq : (box27686_5_gram946_left.bind (run row27686Orientation.signs 32 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1)) = box27686_5_gram947_run0 := by decide +kernel

private def box27686_5_gram947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram947_run0.bind (run row27686Orientation.signs 12 0x907397b2b781b281827192a0a980b1802180b09882a7b197))).map Grid.toRows)
private def box27686_5_gram947_run32 : Option (Grid 12) := box27686_5_gram947_run32Rows.map Grid.ofRows
private theorem box27686_5_gram947_run32_eq : (box27686_5_gram947_run0.bind (run row27686Orientation.signs 12 0x907397b2b781b281827192a0a980b1802180b09882a7b197)) = box27686_5_gram947_run32 := by decide +kernel

private theorem box27686_5_gram947_run : box27686_5_gram946_left.bind (run row27686Orientation.signs 44 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1) = box27686_5_gram947_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1 box27686_5_gram947_run0_eq (box27686_5_gram947_run32_eq)

def box27686_5_gram947 : Tree 12 := .close 44 0x907397b2b781b281827192a0a980b1802180b09882a7b197a087b78391837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a087917497837183708384738173a073807387a1
private theorem box27686_5_gram947_checked : box27686_5_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram946_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram947_run (by decide +kernel)

private def box27686_5_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram946_right.bind (run row27686Orientation.signs 8 0xa081a0518073504343a7708387a1a471))).map Grid.toRows)
private def box27686_5_gram948_run0 : Option (Grid 12) := box27686_5_gram948_run0Rows.map Grid.ofRows
private theorem box27686_5_gram948_run0_eq : (box27686_5_gram946_right.bind (run row27686Orientation.signs 8 0xa081a0518073504343a7708387a1a471)) = box27686_5_gram948_run0 := by decide +kernel

private theorem box27686_5_gram948_run : box27686_5_gram946_right.bind (run row27686Orientation.signs 8 0xa081a0518073504343a7708387a1a471) = box27686_5_gram948_run0 :=
  box27686_5_gram948_run0_eq

private def box27686_5_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram948_run0 0 0 1 7 (-34549226958885) false).map Grid.toRows)
private def box27686_5_gram948_left : Option (Grid 12) := box27686_5_gram948_leftRows.map Grid.ofRows
private theorem box27686_5_gram948_left_eq : splitChild? row27686Orientation.signs box27686_5_gram948_run0 0 0 1 7 (-34549226958885) false = box27686_5_gram948_left := by decide +kernel

private def box27686_5_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram948_run0 0 0 1 7 (-34549226958885) true).map Grid.toRows)
private def box27686_5_gram948_right : Option (Grid 12) := box27686_5_gram948_rightRows.map Grid.ofRows
private theorem box27686_5_gram948_right_eq : splitChild? row27686Orientation.signs box27686_5_gram948_run0 0 0 1 7 (-34549226958885) true = box27686_5_gram948_right := by decide +kernel

private def box27686_5_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram948_left.bind (run row27686Orientation.signs 32 0x21b881a7b197b785b175978391837183b792b762b562b162615287a175a17381b281857182715271923192a0a980978021808270a940983085a782a732a781a7a387a087b1937183708381738073914387a175a14371a2719731873175317031))).map Grid.toRows)
private def box27686_5_gram949_run0 : Option (Grid 12) := box27686_5_gram949_run0Rows.map Grid.ofRows
private theorem box27686_5_gram949_run0_eq : (box27686_5_gram948_left.bind (run row27686Orientation.signs 32 0x21b881a7b197b785b175978391837183b792b762b562b162615287a175a17381b281857182715271923192a0a980978021808270a940983085a782a732a781a7a387a087b1937183708381738073914387a175a14371a2719731873175317031)) = box27686_5_gram949_run0 := by decide +kernel

private def box27686_5_gram949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram949_run0.bind (run row27686Orientation.signs 16 0x21b881a7b197b785b175978391837183b792b762b562b162615287a175a17381))).map Grid.toRows)
private def box27686_5_gram949_run32 : Option (Grid 12) := box27686_5_gram949_run32Rows.map Grid.ofRows
private theorem box27686_5_gram949_run32_eq : (box27686_5_gram949_run0.bind (run row27686Orientation.signs 16 0x21b881a7b197b785b175978391837183b792b762b562b162615287a175a17381)) = box27686_5_gram949_run32 := by decide +kernel

private theorem box27686_5_gram949_run : box27686_5_gram948_left.bind (run row27686Orientation.signs 48 0x21b881a7b197b785b175978391837183b792b762b562b162615287a175a17381b281857182715271923192a0a980978021808270a940983085a782a732a781a7a387a087b1937183708381738073914387a175a14371a2719731873175317031) = box27686_5_gram949_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x21b881a7b197b785b175978391837183b792b762b562b162615287a175a17381b281857182715271923192a0a980978021808270a940983085a782a732a781a7a387a087b1937183708381738073914387a175a14371a2719731873175317031 box27686_5_gram949_run0_eq (box27686_5_gram949_run32_eq)

def box27686_5_gram949 : Tree 12 := .close 48 0x21b881a7b197b785b175978391837183b792b762b562b162615287a175a17381b281857182715271923192a0a980978021808270a940983085a782a732a781a7a387a087b1937183708381738073914387a175a14371a2719731873175317031
private theorem box27686_5_gram949_checked : box27686_5_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram948_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram949_run (by decide +kernel)

private def box27686_5_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram948_right.bind (run row27686Orientation.signs 32 0x63b996b8b3a8b39898b6967598a395a3a983867387a2ba92a372635252a1a9719571a271827197419731923152317621a3216321532121306320321032a721a761a5a983914376a2a3729871a27152719731a621a32121306120321021a760727081a2712130321082a732a721a78173807375a1a3714371a27187317031))).map Grid.toRows)
private def box27686_5_gram950_run0 : Option (Grid 12) := box27686_5_gram950_run0Rows.map Grid.ofRows
private theorem box27686_5_gram950_run0_eq : (box27686_5_gram948_right.bind (run row27686Orientation.signs 32 0x63b996b8b3a8b39898b6967598a395a3a983867387a2ba92a372635252a1a9719571a271827197419731923152317621a3216321532121306320321032a721a761a5a983914376a2a3729871a27152719731a621a32121306120321021a760727081a2712130321082a732a721a78173807375a1a3714371a27187317031)) = box27686_5_gram950_run0 := by decide +kernel

private def box27686_5_gram950_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram950_run0.bind (run row27686Orientation.signs 31 0x63b996b8b3a8b39898b6967598a395a3a983867387a2ba92a372635252a1a9719571a271827197419731923152317621a3216321532121306320321032a7))).map Grid.toRows)
private def box27686_5_gram950_run32 : Option (Grid 12) := box27686_5_gram950_run32Rows.map Grid.ofRows
private theorem box27686_5_gram950_run32_eq : (box27686_5_gram950_run0.bind (run row27686Orientation.signs 31 0x63b996b8b3a8b39898b6967598a395a3a983867387a2ba92a372635252a1a9719571a271827197419731923152317621a3216321532121306320321032a7)) = box27686_5_gram950_run32 := by decide +kernel

private theorem box27686_5_gram950_run : box27686_5_gram948_right.bind (run row27686Orientation.signs 63 0x63b996b8b3a8b39898b6967598a395a3a983867387a2ba92a372635252a1a9719571a271827197419731923152317621a3216321532121306320321032a721a761a5a983914376a2a3729871a27152719731a621a32121306120321021a760727081a2712130321082a732a721a78173807375a1a3714371a27187317031) = box27686_5_gram950_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x63b996b8b3a8b39898b6967598a395a3a983867387a2ba92a372635252a1a9719571a271827197419731923152317621a3216321532121306320321032a721a761a5a983914376a2a3729871a27152719731a621a32121306120321021a760727081a2712130321082a732a721a78173807375a1a3714371a27187317031 box27686_5_gram950_run0_eq (box27686_5_gram950_run32_eq)

def box27686_5_gram950 : Tree 12 := .close 63 0x63b996b8b3a8b39898b6967598a395a3a983867387a2ba92a372635252a1a9719571a271827197419731923152317621a3216321532121306320321032a721a761a5a983914376a2a3729871a27152719731a621a32121306120321021a760727081a2712130321082a732a721a78173807375a1a3714371a27187317031
private theorem box27686_5_gram950_checked : box27686_5_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram948_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram950_run (by decide +kernel)

def box27686_5_gram948 : Tree 12 := .split 8 0xa081a0518073504343a7708387a1a471 1 7 (-34549226958885) box27686_5_gram949 box27686_5_gram950
private theorem box27686_5_gram948_checked : box27686_5_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram946_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram948_run box27686_5_gram948_left_eq box27686_5_gram948_right_eq box27686_5_gram949_checked box27686_5_gram950_checked

def box27686_5_gram946 : Tree 12 := .split 12 0x21303210a273923021303210213032102130327187317031 1 10 (87017731008459) box27686_5_gram947 box27686_5_gram948
theorem box27686_5_gram946_checked : box27686_5_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram918_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram946_run box27686_5_gram946_left_eq box27686_5_gram946_right_eq box27686_5_gram947_checked box27686_5_gram948_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
