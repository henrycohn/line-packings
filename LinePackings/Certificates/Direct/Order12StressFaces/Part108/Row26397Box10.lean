module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box10.box26397_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box10.box26397_10_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box10.box26397_10_gram64

/-! # Gram checks for row 26397 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26397_10_gram22 : Tree 12 := .split 0 0x0 2 4 (-106571260688229) box26397_10_gram23 box26397_10_gram64
private theorem box26397_10_gram22_checked : box26397_10_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_10_gram22_run box26397_10_gram22_left_eq box26397_10_gram22_right_eq box26397_10_gram23_checked box26397_10_gram64_checked

def box26397_10_gram0 : Tree 12 := .split 11 0x321075a971b8a78495a3a04390435261b06160312160 4 7 (-116128698489512) box26397_10_gram1 box26397_10_gram22
private theorem box26397_10_gram0_checked : box26397_10_gram0.checkToFrom row26397Orientation.signs (fun _ => false) box26397_10_start = true :=
  Tree.checkToFrom_split_eq box26397_10_gram0_run box26397_10_gram0_left_eq box26397_10_gram0_right_eq box26397_10_gram1_checked box26397_10_gram22_checked

def box26397_10 : CoherenceTree 12 := .box box26397_10_gram0

theorem box26397_10_checked : box26397_10.withAngles row26397Pattern row26397Orientation.signs row26397Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26397Pattern) (s := row26397Orientation.signs) (cuts := row26397Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box26397_10_gram0)
    box26397_10_start_eq box26397_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
