module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.box27031_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.box27031_14_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.box27031_14_gram204
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.box27031_14_gram281
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.box27031_14_gram346
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.box27031_14_gram425
public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.box27031_14_gram488

/-! # Gram checks for row 27031 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27031_14_gram203 : Tree 12 := .split 1 0x7320 4 7 (-119053892000608) box27031_14_gram204 box27031_14_gram281
private theorem box27031_14_gram203_checked : box27031_14_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram105_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram203_run box27031_14_gram203_left_eq box27031_14_gram203_right_eq box27031_14_gram204_checked box27031_14_gram281_checked

def box27031_14_gram105 : Tree 12 := .split 0 0x0 0 7 (119053892000608) box27031_14_gram106 box27031_14_gram203
private theorem box27031_14_gram105_checked : box27031_14_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram105_run box27031_14_gram105_left_eq box27031_14_gram105_right_eq box27031_14_gram106_checked box27031_14_gram203_checked

def box27031_14_gram1 : Tree 12 := .split 0 0x0 0 10 (-116408165730288) box27031_14_gram2 box27031_14_gram105
private theorem box27031_14_gram1_checked : box27031_14_gram1.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram1_run box27031_14_gram1_left_eq box27031_14_gram1_right_eq box27031_14_gram2_checked box27031_14_gram105_checked

def box27031_14_gram345 : Tree 12 := .split 0 0x0 4 7 (-119053892000608) box27031_14_gram346 box27031_14_gram425
private theorem box27031_14_gram345_checked : box27031_14_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram344_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram345_run box27031_14_gram345_left_eq box27031_14_gram345_right_eq box27031_14_gram346_checked box27031_14_gram425_checked

def box27031_14_gram344 : Tree 12 := .split 0 0x0 0 10 (69434346294148) box27031_14_gram345 box27031_14_gram488
private theorem box27031_14_gram344_checked : box27031_14_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram344_run box27031_14_gram344_left_eq box27031_14_gram344_right_eq box27031_14_gram345_checked box27031_14_gram488_checked

def box27031_14_gram0 : Tree 12 := .split 7 0x423021303210213032102130a083 0 10 (-23486909718070) box27031_14_gram1 box27031_14_gram344
private theorem box27031_14_gram0_checked : box27031_14_gram0.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_start = true :=
  Tree.checkToFrom_split_eq box27031_14_gram0_run box27031_14_gram0_left_eq box27031_14_gram0_right_eq box27031_14_gram1_checked box27031_14_gram344_checked

def box27031_14 : CoherenceTree 12 := .box box27031_14_gram0

theorem box27031_14_checked : box27031_14.withAngles row27031Pattern row27031Orientation.signs row27031Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27031Pattern) (s := row27031Orientation.signs) (cuts := row27031Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27031_14_gram0)
    box27031_14_start_eq box27031_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
