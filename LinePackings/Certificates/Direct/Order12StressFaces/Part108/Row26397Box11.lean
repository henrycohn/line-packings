module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11.box26397_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11.box26397_11_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11.box26397_11_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11.box26397_11_gram66

/-! # Gram checks for row 26397 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26397_11_gram23 : Tree 12 := .split 2 0x32402140 4 7 (-71177256309251) box26397_11_gram24 box26397_11_gram41
private theorem box26397_11_gram23_checked : box26397_11_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram23_run box26397_11_gram23_left_eq box26397_11_gram23_right_eq box26397_11_gram24_checked box26397_11_gram41_checked

def box26397_11_gram22 : Tree 12 := .split 0 0x0 2 4 (-106254462840907) box26397_11_gram23 box26397_11_gram66
private theorem box26397_11_gram22_checked : box26397_11_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram22_run box26397_11_gram22_left_eq box26397_11_gram22_right_eq box26397_11_gram23_checked box26397_11_gram66_checked

def box26397_11_gram0 : Tree 12 := .split 11 0x3210216075a971b8a78495a3a04390435261b0616031 4 7 (-116858542213403) box26397_11_gram1 box26397_11_gram22
private theorem box26397_11_gram0_checked : box26397_11_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_start = true :=
  Tree.checkToFrom_split_eq box26397_11_gram0_run box26397_11_gram0_left_eq box26397_11_gram0_right_eq box26397_11_gram1_checked box26397_11_gram22_checked

def box26397_11 : CoherenceTree 12 := .box box26397_11_gram0

theorem box26397_11_checked : box26397_11.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box26397_11_gram0)
    box26397_11_start_eq box26397_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
