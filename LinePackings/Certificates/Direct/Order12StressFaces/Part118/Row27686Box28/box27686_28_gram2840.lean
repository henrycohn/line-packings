module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram2840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2839_left.bind (run row27686Orientation.signs 17 0x50212130321082737032523121303210823021309173327176519731873175317031))).map Grid.toRows)
private def box27686_28_gram2840_run0 : Option (Grid 12) := box27686_28_gram2840_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2840_run0_eq : (box27686_28_gram2839_left.bind (run row27686Orientation.signs 17 0x50212130321082737032523121303210823021309173327176519731873175317031)) = box27686_28_gram2840_run0 := by decide +kernel

private theorem box27686_28_gram2840_run : box27686_28_gram2839_left.bind (run row27686Orientation.signs 17 0x50212130321082737032523121303210823021309173327176519731873175317031) = box27686_28_gram2840_run0 :=
  box27686_28_gram2840_run0_eq

private def box27686_28_gram2840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2840_run0 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram2840_left : Option (Grid 12) := box27686_28_gram2840_leftRows.map Grid.ofRows
private theorem box27686_28_gram2840_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2840_run0 0 0 1 10 (96415740332583) false = box27686_28_gram2840_left := by decide +kernel

private def box27686_28_gram2840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2840_run0 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram2840_right : Option (Grid 12) := box27686_28_gram2840_rightRows.map Grid.ofRows
private theorem box27686_28_gram2840_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2840_run0 0 0 1 10 (96415740332583) true = box27686_28_gram2840_right := by decide +kernel

private def box27686_28_gram2841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2840_left.bind (run row27686Orientation.signs 32 0x409884a7a48798b6967287a1a4719741873192a08490a98097809840862086b996b884a781a7a487a187a08791837183708381738073967287a182a1a0814081a4718471a271983197318731923190317031602192a08490a980862081a7a087918371837083827381736173807387a1a0819830632084a781a7807387a282a1a971a471a271a051a9416021))).map Grid.toRows)
private def box27686_28_gram2841_run0 : Option (Grid 12) := box27686_28_gram2841_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2841_run0_eq : (box27686_28_gram2840_left.bind (run row27686Orientation.signs 32 0x409884a7a48798b6967287a1a4719741873192a08490a98097809840862086b996b884a781a7a487a187a08791837183708381738073967287a182a1a0814081a4718471a271983197318731923190317031602192a08490a980862081a7a087918371837083827381736173807387a1a0819830632084a781a7807387a282a1a971a471a271a051a9416021)) = box27686_28_gram2841_run0 := by decide +kernel

private def box27686_28_gram2841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2841_run0.bind (run row27686Orientation.signs 32 0x409884a7a48798b6967287a1a4719741873192a08490a98097809840862086b996b884a781a7a487a187a08791837183708381738073967287a182a1a0814081a4718471a271983197318731))).map Grid.toRows)
private def box27686_28_gram2841_run32 : Option (Grid 12) := box27686_28_gram2841_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2841_run32_eq : (box27686_28_gram2841_run0.bind (run row27686Orientation.signs 32 0x409884a7a48798b6967287a1a4719741873192a08490a98097809840862086b996b884a781a7a487a187a08791837183708381738073967287a182a1a0814081a4718471a271983197318731)) = box27686_28_gram2841_run32 := by decide +kernel

private def box27686_28_gram2841_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2841_run32.bind (run row27686Orientation.signs 6 0x409884a7a48798b6967287a1))).map Grid.toRows)
private def box27686_28_gram2841_run64 : Option (Grid 12) := box27686_28_gram2841_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2841_run64_eq : (box27686_28_gram2841_run32.bind (run row27686Orientation.signs 6 0x409884a7a48798b6967287a1)) = box27686_28_gram2841_run64 := by decide +kernel

private theorem box27686_28_gram2841_run : box27686_28_gram2840_left.bind (run row27686Orientation.signs 70 0x409884a7a48798b6967287a1a4719741873192a08490a98097809840862086b996b884a781a7a487a187a08791837183708381738073967287a182a1a0814081a4718471a271983197318731923190317031602192a08490a980862081a7a087918371837083827381736173807387a1a0819830632084a781a7807387a282a1a971a471a271a051a9416021) = box27686_28_gram2841_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x409884a7a48798b6967287a1a4719741873192a08490a98097809840862086b996b884a781a7a487a187a08791837183708381738073967287a182a1a0814081a4718471a271983197318731923190317031602192a08490a980862081a7a087918371837083827381736173807387a1a0819830632084a781a7807387a282a1a971a471a271a051a9416021 box27686_28_gram2841_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x409884a7a48798b6967287a1a4719741873192a08490a98097809840862086b996b884a781a7a487a187a08791837183708381738073967287a182a1a0814081a4718471a271983197318731 box27686_28_gram2841_run32_eq (box27686_28_gram2841_run64_eq))

def box27686_28_gram2841 : Tree 12 := .close 70 0x409884a7a48798b6967287a1a4719741873192a08490a98097809840862086b996b884a781a7a487a187a08791837183708381738073967287a182a1a0814081a4718471a271983197318731923190317031602192a08490a980862081a7a087918371837083827381736173807387a1a0819830632084a781a7807387a282a1a971a471a271a051a9416021
private theorem box27686_28_gram2841_checked : box27686_28_gram2841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2840_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2841_run (by decide +kernel)

private def box27686_28_gram2842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2840_right.bind (run row27686Orientation.signs 23 0x43a761a5a45153415431a62143a761a5a4515431a62143a761a55471a621a32184a7615275a152a1a471a271a051))).map Grid.toRows)
private def box27686_28_gram2842_run0 : Option (Grid 12) := box27686_28_gram2842_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2842_run0_eq : (box27686_28_gram2840_right.bind (run row27686Orientation.signs 23 0x43a761a5a45153415431a62143a761a5a4515431a62143a761a55471a621a32184a7615275a152a1a471a271a051)) = box27686_28_gram2842_run0 := by decide +kernel

private theorem box27686_28_gram2842_run : box27686_28_gram2840_right.bind (run row27686Orientation.signs 23 0x43a761a5a45153415431a62143a761a5a4515431a62143a761a55471a621a32184a7615275a152a1a471a271a051) = box27686_28_gram2842_run0 :=
  box27686_28_gram2842_run0_eq

private def box27686_28_gram2842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2842_run0 0 0 3 7 (126811997377039) false).map Grid.toRows)
private def box27686_28_gram2842_left : Option (Grid 12) := box27686_28_gram2842_leftRows.map Grid.ofRows
private theorem box27686_28_gram2842_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2842_run0 0 0 3 7 (126811997377039) false = box27686_28_gram2842_left := by decide +kernel

private def box27686_28_gram2842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2842_run0 0 0 3 7 (126811997377039) true).map Grid.toRows)
private def box27686_28_gram2842_right : Option (Grid 12) := box27686_28_gram2842_rightRows.map Grid.ofRows
private theorem box27686_28_gram2842_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2842_run0 0 0 3 7 (126811997377039) true = box27686_28_gram2842_right := by decide +kernel

private def box27686_28_gram2843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2842_left.bind (run row27686Orientation.signs 32 0x86b996b898b6984086b996b88073967140515031862187a084a08490984061a5807387a282a14051534154315031a621762184a082a08490984043a761a5a0738073a45140515341543170315031a621))).map Grid.toRows)
private def box27686_28_gram2843_run0 : Option (Grid 12) := box27686_28_gram2843_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2843_run0_eq : (box27686_28_gram2842_left.bind (run row27686Orientation.signs 32 0x86b996b898b6984086b996b88073967140515031862187a084a08490984061a5807387a282a14051534154315031a621762184a082a08490984043a761a5a0738073a45140515341543170315031a621)) = box27686_28_gram2843_run0 := by decide +kernel

private def box27686_28_gram2843_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2843_run0.bind (run row27686Orientation.signs 8 0x86b996b898b6984086b996b880739671))).map Grid.toRows)
private def box27686_28_gram2843_run32 : Option (Grid 12) := box27686_28_gram2843_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2843_run32_eq : (box27686_28_gram2843_run0.bind (run row27686Orientation.signs 8 0x86b996b898b6984086b996b880739671)) = box27686_28_gram2843_run32 := by decide +kernel

private theorem box27686_28_gram2843_run : box27686_28_gram2842_left.bind (run row27686Orientation.signs 40 0x86b996b898b6984086b996b88073967140515031862187a084a08490984061a5807387a282a14051534154315031a621762184a082a08490984043a761a5a0738073a45140515341543170315031a621) = box27686_28_gram2843_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b6984086b996b88073967140515031862187a084a08490984061a5807387a282a14051534154315031a621762184a082a08490984043a761a5a0738073a45140515341543170315031a621 box27686_28_gram2843_run0_eq (box27686_28_gram2843_run32_eq)

def box27686_28_gram2843 : Tree 12 := .close 40 0x86b996b898b6984086b996b88073967140515031862187a084a08490984061a5807387a282a14051534154315031a621762184a082a08490984043a761a5a0738073a45140515341543170315031a621
private theorem box27686_28_gram2843_checked : box27686_28_gram2843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2842_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2843_run (by decide +kernel)

private def box27686_28_gram2844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2842_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_28_gram2844_run0 : Option (Grid 12) := box27686_28_gram2844_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2844_run0_eq : (box27686_28_gram2842_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_28_gram2844_run0 := by decide +kernel

private theorem box27686_28_gram2844_run : box27686_28_gram2842_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_28_gram2844_run0 :=
  box27686_28_gram2844_run0_eq

def box27686_28_gram2844 : Tree 12 := .close 2 0x71a57531
private theorem box27686_28_gram2844_checked : box27686_28_gram2844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2842_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2844_run (by decide +kernel)

def box27686_28_gram2842 : Tree 12 := .split 23 0x43a761a5a45153415431a62143a761a5a4515431a62143a761a55471a621a32184a7615275a152a1a471a271a051 3 7 (126811997377039) box27686_28_gram2843 box27686_28_gram2844
private theorem box27686_28_gram2842_checked : box27686_28_gram2842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2840_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2842_run box27686_28_gram2842_left_eq box27686_28_gram2842_right_eq box27686_28_gram2843_checked box27686_28_gram2844_checked

def box27686_28_gram2840 : Tree 12 := .split 17 0x50212130321082737032523121303210823021309173327176519731873175317031 1 10 (96415740332583) box27686_28_gram2841 box27686_28_gram2842
theorem box27686_28_gram2840_checked : box27686_28_gram2840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2839_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2840_run box27686_28_gram2840_left_eq box27686_28_gram2840_right_eq box27686_28_gram2841_checked box27686_28_gram2842_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
