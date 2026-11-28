module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11.box27688_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11.box27688_11_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11.box27688_11_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box11.box27688_11_gram84

/-! # Gram checks for row 27688 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27688_11_gram17 : Tree 12 := .split 0 0x0 1 7 (-70274246969372) box27688_11_gram18 box27688_11_gram63
private theorem box27688_11_gram17_checked : box27688_11_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_11_gram17_run box27688_11_gram17_left_eq box27688_11_gram17_right_eq box27688_11_gram18_checked box27688_11_gram63_checked

def box27688_11_gram16 : Tree 12 := .split 0 0x0 3 7 (101517968705586) box27688_11_gram17 box27688_11_gram84
private theorem box27688_11_gram16_checked : box27688_11_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_11_gram16_run box27688_11_gram16_left_eq box27688_11_gram16_right_eq box27688_11_gram17_checked box27688_11_gram84_checked

def box27688_11_gram0 : Tree 12 := .split 9 0x321097b476b243512130321073a8b2765481 1 7 (-115052523533645) box27688_11_gram1 box27688_11_gram16
private theorem box27688_11_gram0_checked : box27688_11_gram0.checkToFrom row27688Orientation.signs (fun _ => false) box27688_11_start = true :=
  Tree.checkToFrom_split_eq box27688_11_gram0_run box27688_11_gram0_left_eq box27688_11_gram0_right_eq box27688_11_gram1_checked box27688_11_gram16_checked

def box27688_11 : CoherenceTree 12 := .box box27688_11_gram0

theorem box27688_11_checked : box27688_11.withAngles row27688Pattern row27688Orientation.signs row27688Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27688Pattern) (s := row27688Orientation.signs) (cuts := row27688Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27688_11_gram0)
    box27688_11_start_eq box27688_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
