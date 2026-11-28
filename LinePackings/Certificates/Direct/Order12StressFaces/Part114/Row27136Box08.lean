module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.box27136_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.box27136_8_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.box27136_8_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.box27136_8_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.box27136_8_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box08.box27136_8_gram66

/-! # Gram checks for row 27136 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27136_8_gram29 : Tree 12 := .split 0 0x0 4 7 (-44897307582731) box27136_8_gram30 box27136_8_gram53
private theorem box27136_8_gram29_checked : box27136_8_gram29.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box27136_8_gram29_run box27136_8_gram29_left_eq box27136_8_gram29_right_eq box27136_8_gram30_checked box27136_8_gram53_checked

def box27136_8_gram28 : Tree 12 := .split 0 0x0 3 7 (161973164625161) box27136_8_gram29 box27136_8_gram66
private theorem box27136_8_gram28_checked : box27136_8_gram28.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram28_run box27136_8_gram28_left_eq box27136_8_gram28_right_eq box27136_8_gram29_checked box27136_8_gram66_checked

def box27136_8_gram18 : Tree 12 := .split 1 0xb051 4 7 (-67563580767369) box27136_8_gram19 box27136_8_gram28
private theorem box27136_8_gram18_checked : box27136_8_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram18_run box27136_8_gram18_left_eq box27136_8_gram18_right_eq box27136_8_gram19_checked box27136_8_gram28_checked

def box27136_8_gram2 : Tree 12 := .split 3 0xb198b9a3a974 3 7 (116833522949415) box27136_8_gram3 box27136_8_gram18
private theorem box27136_8_gram2_checked : box27136_8_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_8_gram2_run box27136_8_gram2_left_eq box27136_8_gram2_right_eq box27136_8_gram3_checked box27136_8_gram18_checked

def box27136_8_gram0 : Tree 12 := .split 14 0x3210927676922130321092762130a697719454a3ba53a04376929041 4 7 (-112896127136645) box27136_8_gram1 box27136_8_gram2
private theorem box27136_8_gram0_checked : box27136_8_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_8_start = true :=
  Tree.checkToFrom_split_eq box27136_8_gram0_run box27136_8_gram0_left_eq box27136_8_gram0_right_eq box27136_8_gram1_checked box27136_8_gram2_checked

def box27136_8 : CoherenceTree 12 := .box box27136_8_gram0

theorem box27136_8_checked : box27136_8.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27136_8_gram0)
    box27136_8_start_eq box27136_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
