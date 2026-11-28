module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.box17156_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.box17156_13_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.box17156_13_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.box17156_13_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.box17156_13_gram56

/-! # Gram checks for row 17156 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17156_13_gram10 : Tree 12 := .split 0 0x0 1 2 (52397544705063) box17156_13_gram11 box17156_13_gram32
private theorem box17156_13_gram10_checked : box17156_13_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram10_run box17156_13_gram10_left_eq box17156_13_gram10_right_eq box17156_13_gram11_checked box17156_13_gram32_checked

def box17156_13_gram2 : Tree 12 := .split 0 0x0 1 6 (-164640929912197) box17156_13_gram3 box17156_13_gram10
private theorem box17156_13_gram2_checked : box17156_13_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram2_run box17156_13_gram2_left_eq box17156_13_gram2_right_eq box17156_13_gram3_checked box17156_13_gram10_checked

def box17156_13_gram1 : Tree 12 := .split 0 0x0 1 2 (77112797307798) box17156_13_gram2 box17156_13_gram47
private theorem box17156_13_gram1_checked : box17156_13_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram1_run box17156_13_gram1_left_eq box17156_13_gram1_right_eq box17156_13_gram2_checked box17156_13_gram47_checked

def box17156_13_gram0 : Tree 12 := .split 2 0x92757352 1 6 (-120321873988821) box17156_13_gram1 box17156_13_gram56
private theorem box17156_13_gram0_checked : box17156_13_gram0.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_start = true :=
  Tree.checkToFrom_split_eq box17156_13_gram0_run box17156_13_gram0_left_eq box17156_13_gram0_right_eq box17156_13_gram1_checked box17156_13_gram56_checked

def box17156_13 : CoherenceTree 12 := .box box17156_13_gram0

theorem box17156_13_checked : box17156_13.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17156Pattern) (s := row17156Orientation.signs) (cuts := row17156Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box17156_13_gram0)
    box17156_13_start_eq box17156_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
