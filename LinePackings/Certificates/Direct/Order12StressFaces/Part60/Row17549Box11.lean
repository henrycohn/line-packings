module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box11.box17549_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box11.box17549_11_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box11.box17549_11_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box11.box17549_11_gram30

/-! # Gram checks for row 17549 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17549_11_gram5 : Tree 12 := .split 3 0x426564b23241 1 5 (163571857746970) box17549_11_gram6 box17549_11_gram17
private theorem box17549_11_gram5_checked : box17549_11_gram5.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box17549_11_gram5_run box17549_11_gram5_left_eq box17549_11_gram5_right_eq box17549_11_gram6_checked box17549_11_gram17_checked

def box17549_11_gram4 : Tree 12 := .split 2 0x426564b2 1 2 (89969324970444) box17549_11_gram5 box17549_11_gram30
private theorem box17549_11_gram4_checked : box17549_11_gram4.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box17549_11_gram4_run box17549_11_gram4_left_eq box17549_11_gram4_right_eq box17549_11_gram5_checked box17549_11_gram30_checked

def box17549_11_gram0 : Tree 12 := .split 0 0x0 1 5 (118922601472234) box17549_11_gram1 box17549_11_gram4
private theorem box17549_11_gram0_checked : box17549_11_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_11_start = true :=
  Tree.checkToFrom_split_eq box17549_11_gram0_run box17549_11_gram0_left_eq box17549_11_gram0_right_eq box17549_11_gram1_checked box17549_11_gram4_checked

def box17549_11 : CoherenceTree 12 := .box box17549_11_gram0

theorem box17549_11_checked : box17549_11.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box17549_11_gram0)
    box17549_11_start_eq box17549_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
