module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram860_right.bind (run row27686Orientation.signs 11 0x21303210213032109230213084714371327187317031))).map Grid.toRows)
private def box27686_3_gram888_run0 : Option (Grid 12) := box27686_3_gram888_run0Rows.map Grid.ofRows
private theorem box27686_3_gram888_run0_eq : (box27686_3_gram860_right.bind (run row27686Orientation.signs 11 0x21303210213032109230213084714371327187317031)) = box27686_3_gram888_run0 := by decide +kernel

private theorem box27686_3_gram888_run : box27686_3_gram860_right.bind (run row27686Orientation.signs 11 0x21303210213032109230213084714371327187317031) = box27686_3_gram888_run0 :=
  box27686_3_gram888_run0_eq

private def box27686_3_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram888_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram888_left : Option (Grid 12) := box27686_3_gram888_leftRows.map Grid.ofRows
private theorem box27686_3_gram888_left_eq : splitChild? row27686Orientation.signs box27686_3_gram888_run0 0 0 1 10 (86208089128671) false = box27686_3_gram888_left := by decide +kernel

private def box27686_3_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram888_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram888_right : Option (Grid 12) := box27686_3_gram888_rightRows.map Grid.ofRows
private theorem box27686_3_gram888_right_eq : splitChild? row27686Orientation.signs box27686_3_gram888_run0 0 0 1 10 (86208089128671) true = box27686_3_gram888_right := by decide +kernel

private def box27686_3_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram888_left.bind (run row27686Orientation.signs 32 0x907397b270b2b792b072b7817381b2818271973192a0a9809780b1802180b09882a7b197a08791837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a0879174b78397837183708384738173807387a1))).map Grid.toRows)
private def box27686_3_gram889_run0 : Option (Grid 12) := box27686_3_gram889_run0Rows.map Grid.ofRows
private theorem box27686_3_gram889_run0_eq : (box27686_3_gram888_left.bind (run row27686Orientation.signs 32 0x907397b270b2b792b072b7817381b2818271973192a0a9809780b1802180b09882a7b197a08791837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a0879174b78397837183708384738173807387a1)) = box27686_3_gram889_run0 := by decide +kernel

private def box27686_3_gram889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram889_run0.bind (run row27686Orientation.signs 17 0x907397b270b2b792b072b7817381b2818271973192a0a9809780b1802180b09882a7))).map Grid.toRows)
private def box27686_3_gram889_run32 : Option (Grid 12) := box27686_3_gram889_run32Rows.map Grid.ofRows
private theorem box27686_3_gram889_run32_eq : (box27686_3_gram889_run0.bind (run row27686Orientation.signs 17 0x907397b270b2b792b072b7817381b2818271973192a0a9809780b1802180b09882a7)) = box27686_3_gram889_run32 := by decide +kernel

private theorem box27686_3_gram889_run : box27686_3_gram888_left.bind (run row27686Orientation.signs 49 0x907397b270b2b792b072b7817381b2818271973192a0a9809780b1802180b09882a7b197a08791837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a0879174b78397837183708384738173807387a1) = box27686_3_gram889_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x907397b270b2b792b072b7817381b2818271973192a0a9809780b1802180b09882a7b197a08791837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a0879174b78397837183708384738173807387a1 box27686_3_gram889_run0_eq (box27686_3_gram889_run32_eq)

def box27686_3_gram889 : Tree 12 := .close 49 0x907397b270b2b792b072b7817381b2818271973192a0a9809780b1802180b09882a7b197a08791837183b0838173904387a1b7817381a081a9714371a271974198319731873180317031a9809840a0879174b78397837183708384738173807387a1
private theorem box27686_3_gram889_checked : box27686_3_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram888_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram889_run (by decide +kernel)

private def box27686_3_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram888_right.bind (run row27686Orientation.signs 6 0xa051a28770838273504387a1))).map Grid.toRows)
private def box27686_3_gram890_run0 : Option (Grid 12) := box27686_3_gram890_run0Rows.map Grid.ofRows
private theorem box27686_3_gram890_run0_eq : (box27686_3_gram888_right.bind (run row27686Orientation.signs 6 0xa051a28770838273504387a1)) = box27686_3_gram890_run0 := by decide +kernel

private theorem box27686_3_gram890_run : box27686_3_gram888_right.bind (run row27686Orientation.signs 6 0xa051a28770838273504387a1) = box27686_3_gram890_run0 :=
  box27686_3_gram890_run0_eq

private def box27686_3_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram890_run0 0 0 1 7 (-33923925882866) false).map Grid.toRows)
private def box27686_3_gram890_left : Option (Grid 12) := box27686_3_gram890_leftRows.map Grid.ofRows
private theorem box27686_3_gram890_left_eq : splitChild? row27686Orientation.signs box27686_3_gram890_run0 0 0 1 7 (-33923925882866) false = box27686_3_gram890_left := by decide +kernel

private def box27686_3_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram890_run0 0 0 1 7 (-33923925882866) true).map Grid.toRows)
private def box27686_3_gram890_right : Option (Grid 12) := box27686_3_gram890_rightRows.map Grid.ofRows
private theorem box27686_3_gram890_right_eq : splitChild? row27686Orientation.signs box27686_3_gram890_run0 0 0 1 7 (-33923925882866) true = box27686_3_gram890_right := by decide +kernel

private def box27686_3_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram890_left.bind (run row27686Orientation.signs 32 0xb197b785b17591837183b792b182b762b562b162615287a175a1b2818571827152719731923192a0a980978021808270984085a784a782a732a781a7a387a0879274b19391837183708381738073914387a175a142a19871a471a2719731873175317031))).map Grid.toRows)
private def box27686_3_gram891_run0 : Option (Grid 12) := box27686_3_gram891_run0Rows.map Grid.ofRows
private theorem box27686_3_gram891_run0_eq : (box27686_3_gram890_left.bind (run row27686Orientation.signs 32 0xb197b785b17591837183b792b182b762b562b162615287a175a1b2818571827152719731923192a0a980978021808270984085a784a782a732a781a7a387a0879274b19391837183708381738073914387a175a142a19871a471a2719731873175317031)) = box27686_3_gram891_run0 := by decide +kernel

private def box27686_3_gram891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram891_run0.bind (run row27686Orientation.signs 18 0xb197b785b17591837183b792b182b762b562b162615287a175a1b2818571827152719731))).map Grid.toRows)
private def box27686_3_gram891_run32 : Option (Grid 12) := box27686_3_gram891_run32Rows.map Grid.ofRows
private theorem box27686_3_gram891_run32_eq : (box27686_3_gram891_run0.bind (run row27686Orientation.signs 18 0xb197b785b17591837183b792b182b762b562b162615287a175a1b2818571827152719731)) = box27686_3_gram891_run32 := by decide +kernel

private theorem box27686_3_gram891_run : box27686_3_gram890_left.bind (run row27686Orientation.signs 50 0xb197b785b17591837183b792b182b762b562b162615287a175a1b2818571827152719731923192a0a980978021808270984085a784a782a732a781a7a387a0879274b19391837183708381738073914387a175a142a19871a471a2719731873175317031) = box27686_3_gram891_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb197b785b17591837183b792b182b762b562b162615287a175a1b2818571827152719731923192a0a980978021808270984085a784a782a732a781a7a387a0879274b19391837183708381738073914387a175a142a19871a471a2719731873175317031 box27686_3_gram891_run0_eq (box27686_3_gram891_run32_eq)

def box27686_3_gram891 : Tree 12 := .close 50 0xb197b785b17591837183b792b182b762b562b162615287a175a1b2818571827152719731923192a0a980978021808270984085a784a782a732a781a7a387a0879274b19391837183708381738073914387a175a142a19871a471a2719731873175317031
private theorem box27686_3_gram891_checked : box27686_3_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram890_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram891_run (by decide +kernel)

private def box27686_3_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram890_right.bind (run row27686Orientation.signs 32 0x21868675617587a385a382a38672a372a27182717621a321532121306120321032a721a776a2607270818571a2715271a3212130321021a7807387a1a2712130321032a721a7817375a1a371a27187317031))).map Grid.toRows)
private def box27686_3_gram892_run0 : Option (Grid 12) := box27686_3_gram892_run0Rows.map Grid.ofRows
private theorem box27686_3_gram892_run0_eq : (box27686_3_gram890_right.bind (run row27686Orientation.signs 32 0x21868675617587a385a382a38672a372a27182717621a321532121306120321032a721a776a2607270818571a2715271a3212130321021a7807387a1a2712130321032a721a7817375a1a371a27187317031)) = box27686_3_gram892_run0 := by decide +kernel

private def box27686_3_gram892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram892_run0.bind (run row27686Orientation.signs 9 0x21868675617587a385a382a38672a372a271))).map Grid.toRows)
private def box27686_3_gram892_run32 : Option (Grid 12) := box27686_3_gram892_run32Rows.map Grid.ofRows
private theorem box27686_3_gram892_run32_eq : (box27686_3_gram892_run0.bind (run row27686Orientation.signs 9 0x21868675617587a385a382a38672a372a271)) = box27686_3_gram892_run32 := by decide +kernel

private theorem box27686_3_gram892_run : box27686_3_gram890_right.bind (run row27686Orientation.signs 41 0x21868675617587a385a382a38672a372a27182717621a321532121306120321032a721a776a2607270818571a2715271a3212130321021a7807387a1a2712130321032a721a7817375a1a371a27187317031) = box27686_3_gram892_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x21868675617587a385a382a38672a372a27182717621a321532121306120321032a721a776a2607270818571a2715271a3212130321021a7807387a1a2712130321032a721a7817375a1a371a27187317031 box27686_3_gram892_run0_eq (box27686_3_gram892_run32_eq)

def box27686_3_gram892 : Tree 12 := .close 41 0x21868675617587a385a382a38672a372a27182717621a321532121306120321032a721a776a2607270818571a2715271a3212130321021a7807387a1a2712130321032a721a7817375a1a371a27187317031
private theorem box27686_3_gram892_checked : box27686_3_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram890_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram892_run (by decide +kernel)

def box27686_3_gram890 : Tree 12 := .split 6 0xa051a28770838273504387a1 1 7 (-33923925882866) box27686_3_gram891 box27686_3_gram892
private theorem box27686_3_gram890_checked : box27686_3_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram888_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram890_run box27686_3_gram890_left_eq box27686_3_gram890_right_eq box27686_3_gram891_checked box27686_3_gram892_checked

def box27686_3_gram888 : Tree 12 := .split 11 0x21303210213032109230213084714371327187317031 1 10 (86208089128671) box27686_3_gram889 box27686_3_gram890
theorem box27686_3_gram888_checked : box27686_3_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram860_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram888_run box27686_3_gram888_left_eq box27686_3_gram888_right_eq box27686_3_gram889_checked box27686_3_gram890_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
