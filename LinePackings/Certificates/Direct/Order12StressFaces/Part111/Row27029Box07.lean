module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box07.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box07.box27029_7_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box07.box27029_7_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box07.box27029_7_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box07.box27029_7_gram62

/-! # Gram checks for row 27029 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27029_7_gram36 : Tree 12 := .split 0 0x0 1 11 (162743898623414) box27029_7_gram37 box27029_7_gram62
private theorem box27029_7_gram36_checked : box27029_7_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram36_run box27029_7_gram36_left_eq box27029_7_gram36_right_eq box27029_7_gram37_checked box27029_7_gram62_checked

def box27029_7_gram34 : Tree 12 := .split 3 0x61b5b781b351 3 11 (-77896610302864) box27029_7_gram35 box27029_7_gram36
private theorem box27029_7_gram34_checked : box27029_7_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_7_gram34_run box27029_7_gram34_left_eq box27029_7_gram34_right_eq box27029_7_gram35_checked box27029_7_gram36_checked

def box27029_7_gram0 : Tree 12 := .split 9 0x54103210a05150212150b352b05270528271 1 11 (118744426852852) box27029_7_gram1 box27029_7_gram34
private theorem box27029_7_gram0_checked : box27029_7_gram0.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_start = true :=
  Tree.checkToFrom_split_eq box27029_7_gram0_run box27029_7_gram0_left_eq box27029_7_gram0_right_eq box27029_7_gram1_checked box27029_7_gram34_checked

def box27029_7 : CoherenceTree 12 := .box box27029_7_gram0

theorem box27029_7_checked : box27029_7.withAngles row27029Pattern row27029Orientation.signs row27029Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27029Pattern) (s := row27029Orientation.signs) (cuts := row27029Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27029_7_gram0)
    box27029_7_start_eq box27029_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
