module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box05.box27136_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box05.box27136_5_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box05.box27136_5_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box05.box27136_5_gram24

/-! # Gram checks for row 27136 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27136_5_gram14 : Tree 12 := .split 0 0x0 4 7 (-65397079532511) box27136_5_gram15 box27136_5_gram24
private theorem box27136_5_gram14_checked : box27136_5_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27136_5_gram14_run box27136_5_gram14_left_eq box27136_5_gram14_right_eq box27136_5_gram15_checked box27136_5_gram24_checked

def box27136_5_gram2 : Tree 12 := .split 4 0xb051b198b9a3a974 3 7 (114756288986714) box27136_5_gram3 box27136_5_gram14
private theorem box27136_5_gram2_checked : box27136_5_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_5_gram2_run box27136_5_gram2_left_eq box27136_5_gram2_right_eq box27136_5_gram3_checked box27136_5_gram14_checked

def box27136_5_gram0 : Tree 12 := .split 15 0x92767692321092767692213032106497429754a3ba53a043904121303210 4 7 (-111810604827335) box27136_5_gram1 box27136_5_gram2
private theorem box27136_5_gram0_checked : box27136_5_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_5_start = true :=
  Tree.checkToFrom_split_eq box27136_5_gram0_run box27136_5_gram0_left_eq box27136_5_gram0_right_eq box27136_5_gram1_checked box27136_5_gram2_checked

def box27136_5 : CoherenceTree 12 := .box box27136_5_gram0

theorem box27136_5_checked : box27136_5.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27136_5_gram0)
    box27136_5_start_eq box27136_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
