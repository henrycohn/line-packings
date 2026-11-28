module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.box12898_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.box12898_15_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.box12898_15_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.box12898_15_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.box12898_15_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.box12898_15_gram124

/-! # Gram checks for row 12898 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12898_15_gram45 : Tree 12 := .split 0 0x0 6 7 (52354182665581) box12898_15_gram46 box12898_15_gram67
private theorem box12898_15_gram45_checked : box12898_15_gram45.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram45_run box12898_15_gram45_left_eq box12898_15_gram45_right_eq box12898_15_gram46_checked box12898_15_gram67_checked

def box12898_15_gram44 : Tree 12 := .split 0 0x0 7 8 (159047404308879) box12898_15_gram45 box12898_15_gram104
private theorem box12898_15_gram44_checked : box12898_15_gram44.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram44_run box12898_15_gram44_left_eq box12898_15_gram44_right_eq box12898_15_gram45_checked box12898_15_gram104_checked

def box12898_15_gram43 : Tree 12 := .split 0 0x0 6 7 (74831993377561) box12898_15_gram44 box12898_15_gram111
private theorem box12898_15_gram43_checked : box12898_15_gram43.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram43_run box12898_15_gram43_left_eq box12898_15_gram43_right_eq box12898_15_gram44_checked box12898_15_gram111_checked

def box12898_15_gram1 : Tree 12 := .split 0 0x0 7 8 (117282897398217) box12898_15_gram2 box12898_15_gram43
private theorem box12898_15_gram1_checked : box12898_15_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram1_run box12898_15_gram1_left_eq box12898_15_gram1_right_eq box12898_15_gram2_checked box12898_15_gram43_checked

def box12898_15_gram0 : Tree 12 := .split 10 0x21306032326060323260a9426032b29564a3a263 6 7 (119787614801520) box12898_15_gram1 box12898_15_gram124
private theorem box12898_15_gram0_checked : box12898_15_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_start = true :=
  Tree.checkToFrom_split_eq box12898_15_gram0_run box12898_15_gram0_left_eq box12898_15_gram0_right_eq box12898_15_gram1_checked box12898_15_gram124_checked

def box12898_15 : CoherenceTree 12 := .box box12898_15_gram0

theorem box12898_15_checked : box12898_15.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12898_15_gram0)
    box12898_15_start_eq box12898_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
