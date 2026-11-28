module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.box27516_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.box27516_13_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.box27516_13_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.box27516_13_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.box27516_13_gram56

/-! # Gram checks for row 27516 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27516_13_gram18 : Tree 12 := .split 0 0x0 1 9 (92805343770032) box27516_13_gram19 box27516_13_gram30
private theorem box27516_13_gram18_checked : box27516_13_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram18_run box27516_13_gram18_left_eq box27516_13_gram18_right_eq box27516_13_gram19_checked box27516_13_gram30_checked

def box27516_13_gram17 : Tree 12 := .split 0 0x0 5 9 (-66263431973854) box27516_13_gram18 box27516_13_gram47
private theorem box27516_13_gram17_checked : box27516_13_gram17.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram17_run box27516_13_gram17_left_eq box27516_13_gram17_right_eq box27516_13_gram18_checked box27516_13_gram47_checked

def box27516_13_gram16 : Tree 12 := .split 0 0x0 1 9 (129449587584145) box27516_13_gram17 box27516_13_gram56
private theorem box27516_13_gram16_checked : box27516_13_gram16.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_13_gram16_run box27516_13_gram16_left_eq box27516_13_gram16_right_eq box27516_13_gram17_checked box27516_13_gram56_checked

def box27516_13_gram0 : Tree 12 := .split 2 0x9184b261 5 9 (-104844571845380) box27516_13_gram1 box27516_13_gram16
private theorem box27516_13_gram0_checked : box27516_13_gram0.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_start = true :=
  Tree.checkToFrom_split_eq box27516_13_gram0_run box27516_13_gram0_left_eq box27516_13_gram0_right_eq box27516_13_gram1_checked box27516_13_gram16_checked

def box27516_13 : CoherenceTree 12 := .box box27516_13_gram0

theorem box27516_13_checked : box27516_13.withAngles row27516Pattern row27516Orientation.signs row27516Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27516Pattern) (s := row27516Orientation.signs) (cuts := row27516Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27516_13_gram0)
    box27516_13_start_eq box27516_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
