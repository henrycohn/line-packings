module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.box27702_11_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.box27702_11_gram34
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.box27702_11_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.box27702_11_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.box27702_11_gram90

/-! # Gram checks for row 27702 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_11_gram47 : Tree 12 := .split 1 0xb041 3 11 (-88858824052807) box27702_11_gram48 box27702_11_gram77
private theorem box27702_11_gram47_checked : box27702_11_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram47_run box27702_11_gram47_left_eq box27702_11_gram47_right_eq box27702_11_gram48_checked box27702_11_gram77_checked

def box27702_11_gram33 : Tree 12 := .split 3 0x849343b998b3 1 11 (66051939989892) box27702_11_gram34 box27702_11_gram47
private theorem box27702_11_gram33_checked : box27702_11_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram33_run box27702_11_gram33_left_eq box27702_11_gram33_right_eq box27702_11_gram34_checked box27702_11_gram47_checked

def box27702_11_gram1 : Tree 12 := .split 0 0x0 3 11 (-128646254042440) box27702_11_gram2 box27702_11_gram33
private theorem box27702_11_gram1_checked : box27702_11_gram1.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram1_run box27702_11_gram1_left_eq box27702_11_gram1_right_eq box27702_11_gram2_checked box27702_11_gram33_checked

def box27702_11_gram0 : Tree 12 := .split 14 0xb296321092b621303210b2962130321092b621303210b2962130b041 1 11 (106607909574686) box27702_11_gram1 box27702_11_gram90
private theorem box27702_11_gram0_checked : box27702_11_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_start = true :=
  Tree.checkToFrom_split_eq box27702_11_gram0_run box27702_11_gram0_left_eq box27702_11_gram0_right_eq box27702_11_gram1_checked box27702_11_gram90_checked

def box27702_11 : CoherenceTree 12 := .box box27702_11_gram0

theorem box27702_11_checked : box27702_11.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27702_11_gram0)
    box27702_11_start_eq box27702_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
