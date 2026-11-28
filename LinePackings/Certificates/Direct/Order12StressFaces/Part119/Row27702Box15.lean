module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.box27702_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.box27702_15_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.box27702_15_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.box27702_15_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.box27702_15_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.box27702_15_gram112

/-! # Gram checks for row 27702 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27702_15_gram32 : Tree 12 := .split 2 0xa3b8ba53 1 11 (68516921194913) box27702_15_gram33 box27702_15_gram54
private theorem box27702_15_gram32_checked : box27702_15_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram32_run box27702_15_gram32_left_eq box27702_15_gram32_right_eq box27702_15_gram33_checked box27702_15_gram54_checked

def box27702_15_gram83 : Tree 12 := .split 5 0x43b963b898b386b3b093 1 11 (68516921194913) box27702_15_gram84 box27702_15_gram89
private theorem box27702_15_gram83_checked : box27702_15_gram83.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram83_run box27702_15_gram83_left_eq box27702_15_gram83_right_eq box27702_15_gram84_checked box27702_15_gram89_checked

def box27702_15_gram31 : Tree 12 := .split 0 0x0 3 11 (-91553004433140) box27702_15_gram32 box27702_15_gram83
private theorem box27702_15_gram31_checked : box27702_15_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram31_run box27702_15_gram31_left_eq box27702_15_gram31_right_eq box27702_15_gram32_checked box27702_15_gram83_checked

def box27702_15_gram30 : Tree 12 := .split 0 0x0 1 11 (107157470436225) box27702_15_gram31 box27702_15_gram112
private theorem box27702_15_gram30_checked : box27702_15_gram30.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram30_run box27702_15_gram30_left_eq box27702_15_gram30_right_eq box27702_15_gram31_checked box27702_15_gram112_checked

def box27702_15_gram0 : Tree 12 := .split 12 0xb2962130321092b6b2962130321092b6b296a953b0412130 3 11 (-130934955505240) box27702_15_gram1 box27702_15_gram30
private theorem box27702_15_gram0_checked : box27702_15_gram0.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_start = true :=
  Tree.checkToFrom_split_eq box27702_15_gram0_run box27702_15_gram0_left_eq box27702_15_gram0_right_eq box27702_15_gram1_checked box27702_15_gram30_checked

def box27702_15 : CoherenceTree 12 := .box box27702_15_gram0

theorem box27702_15_checked : box27702_15.withAngles row27702Pattern row27702Orientation.signs row27702Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27702Pattern) (s := row27702Orientation.signs) (cuts := row27702Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27702_15_gram0)
    box27702_15_start_eq box27702_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
