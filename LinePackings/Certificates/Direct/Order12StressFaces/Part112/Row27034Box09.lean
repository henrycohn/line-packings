module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.box27034_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.box27034_9_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.box27034_9_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.box27034_9_gram128
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.box27034_9_gram220
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.box27034_9_gram299
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.box27034_9_gram363
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.box27034_9_gram434

/-! # Gram checks for row 27034 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27034_9_gram5 : Tree 12 := .split 0 0x0 4 6 (-115399824534878) box27034_9_gram6 box27034_9_gram79
private theorem box27034_9_gram5_checked : box27034_9_gram5.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram5_run box27034_9_gram5_left_eq box27034_9_gram5_right_eq box27034_9_gram6_checked box27034_9_gram79_checked

def box27034_9_gram1 : Tree 12 := .split 0 0x0 0 11 (-74485741705288) box27034_9_gram2 box27034_9_gram5
private theorem box27034_9_gram1_checked : box27034_9_gram1.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram1_run box27034_9_gram1_left_eq box27034_9_gram1_right_eq box27034_9_gram2_checked box27034_9_gram5_checked

def box27034_9_gram219 : Tree 12 := .split 1 0x6120 4 6 (-115399824534878) box27034_9_gram220 box27034_9_gram299
private theorem box27034_9_gram219_checked : box27034_9_gram219.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram127_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram219_run box27034_9_gram219_left_eq box27034_9_gram219_right_eq box27034_9_gram220_checked box27034_9_gram299_checked

def box27034_9_gram127 : Tree 12 := .split 0 0x0 0 6 (115399824534877) box27034_9_gram128 box27034_9_gram219
private theorem box27034_9_gram127_checked : box27034_9_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram126_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram127_run box27034_9_gram127_left_eq box27034_9_gram127_right_eq box27034_9_gram128_checked box27034_9_gram219_checked

def box27034_9_gram362 : Tree 12 := .split 0 0x0 0 6 (115399824534877) box27034_9_gram363 box27034_9_gram434
private theorem box27034_9_gram362_checked : box27034_9_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram126_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram362_run box27034_9_gram362_left_eq box27034_9_gram362_right_eq box27034_9_gram363_checked box27034_9_gram434_checked

def box27034_9_gram126 : Tree 12 := .split 0 0x0 0 11 (113492914236798) box27034_9_gram127 box27034_9_gram362
private theorem box27034_9_gram126_checked : box27034_9_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram126_run box27034_9_gram126_left_eq box27034_9_gram126_right_eq box27034_9_gram127_checked box27034_9_gram362_checked

def box27034_9_gram0 : Tree 12 := .split 7 0x421032102130321021303210b051 0 11 (19503586265755) box27034_9_gram1 box27034_9_gram126
private theorem box27034_9_gram0_checked : box27034_9_gram0.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_start = true :=
  Tree.checkToFrom_split_eq box27034_9_gram0_run box27034_9_gram0_left_eq box27034_9_gram0_right_eq box27034_9_gram1_checked box27034_9_gram126_checked

def box27034_9 : CoherenceTree 12 := .box box27034_9_gram0

theorem box27034_9_checked : box27034_9.withAngles row27034Pattern row27034Orientation.signs row27034Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27034Pattern) (s := row27034Orientation.signs) (cuts := row27034Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27034_9_gram0)
    box27034_9_start_eq box27034_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
