module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06.box29424_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06.box29424_6_gram12
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06.box29424_6_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06.box29424_6_gram42

/-! # Gram checks for row 29424 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29424_6_gram11 : Tree 12 := .split 1 0x3240 0 8 (162907204050116) box29424_6_gram12 box29424_6_gram23
private theorem box29424_6_gram11_checked : box29424_6_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box29424_6_gram11_run box29424_6_gram11_left_eq box29424_6_gram11_right_eq box29424_6_gram12_checked box29424_6_gram23_checked

def box29424_6_gram10 : Tree 12 := .split 0 0x0 2 4 (-102085939480377) box29424_6_gram11 box29424_6_gram42
private theorem box29424_6_gram10_checked : box29424_6_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box29424_6_gram10_run box29424_6_gram10_left_eq box29424_6_gram10_right_eq box29424_6_gram11_checked box29424_6_gram42_checked

def box29424_6_gram0 : Tree 12 := .split 2 0x71407130 0 8 (119440473613190) box29424_6_gram1 box29424_6_gram10
private theorem box29424_6_gram0_checked : box29424_6_gram0.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_start = true :=
  Tree.checkToFrom_split_eq box29424_6_gram0_run box29424_6_gram0_left_eq box29424_6_gram0_right_eq box29424_6_gram1_checked box29424_6_gram10_checked

def box29424_6 : CoherenceTree 12 := .box box29424_6_gram0

theorem box29424_6_checked : box29424_6.withAngles row29424Pattern row29424Orientation.signs row29424Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29424Pattern) (s := row29424Orientation.signs) (cuts := row29424Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box29424_6_gram0)
    box29424_6_start_eq box29424_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
