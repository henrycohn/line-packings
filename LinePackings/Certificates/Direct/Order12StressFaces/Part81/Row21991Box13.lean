module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box13.box21991_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box13.box21991_13_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box13.box21991_13_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box13.box21991_13_gram22

/-! # Gram checks for row 21991 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21991_13_gram18 : Tree 12 := .split 0 0x0 0 7 (172816878386013) box21991_13_gram19 box21991_13_gram22
private theorem box21991_13_gram18_checked : box21991_13_gram18.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box21991_13_gram18_run box21991_13_gram18_left_eq box21991_13_gram18_right_eq box21991_13_gram19_checked box21991_13_gram22_checked

def box21991_13_gram4 : Tree 12 := .split 1 0xa253 0 8 (147710261271363) box21991_13_gram5 box21991_13_gram18
private theorem box21991_13_gram4_checked : box21991_13_gram4.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box21991_13_gram4_run box21991_13_gram4_left_eq box21991_13_gram4_right_eq box21991_13_gram5_checked box21991_13_gram18_checked

def box21991_13_gram0 : Tree 12 := .split 14 0x8051502121303210738571852130321097bab3a9a5b785b7a5872185 0 7 (136304335029521) box21991_13_gram1 box21991_13_gram4
private theorem box21991_13_gram0_checked : box21991_13_gram0.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_start = true :=
  Tree.checkToFrom_split_eq box21991_13_gram0_run box21991_13_gram0_left_eq box21991_13_gram0_right_eq box21991_13_gram1_checked box21991_13_gram4_checked

def box21991_13 : CoherenceTree 12 := .box box21991_13_gram0

theorem box21991_13_checked : box21991_13.withAngles row21991Pattern row21991Orientation.signs row21991Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21991Pattern) (s := row21991Orientation.signs) (cuts := row21991Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21991_13_gram0)
    box21991_13_start_eq box21991_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
