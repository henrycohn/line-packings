module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box15.box12117_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box15.box12117_15_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Box15.box12117_15_gram14

/-! # Gram checks for row 12117 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12117_15_gram10 : Tree 12 := .split 0 0x0 5 11 (-114833414896401) box12117_15_gram11 box12117_15_gram14
private theorem box12117_15_gram10_checked : box12117_15_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_15_gram10_run box12117_15_gram10_left_eq box12117_15_gram10_right_eq box12117_15_gram11_checked box12117_15_gram14_checked

def box12117_15_gram0 : Tree 12 := .split 16 0x81732130321074a687b3b17321303210a7b8b3877496a96487b3403121305120 5 9 (-115344141586572) box12117_15_gram1 box12117_15_gram10
private theorem box12117_15_gram0_checked : box12117_15_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_15_start = true :=
  Tree.checkToFrom_split_eq box12117_15_gram0_run box12117_15_gram0_left_eq box12117_15_gram0_right_eq box12117_15_gram1_checked box12117_15_gram10_checked

def box12117_15 : CoherenceTree 12 := .box box12117_15_gram0

theorem box12117_15_checked : box12117_15.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12117_15_gram0)
    box12117_15_start_eq box12117_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
