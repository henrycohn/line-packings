module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.box12133_0_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.box12133_0_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.box12133_0_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.box12133_0_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.box12133_0_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.box12133_0_gram141
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box00.box12133_0_gram142

/-! # Gram checks for row 12133 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_0_gram2 : Tree 12 := .split 0 0x0 4 8 (92857791537020) box12133_0_gram3 box12133_0_gram54
private theorem box12133_0_gram2_checked : box12133_0_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram2_run box12133_0_gram2_left_eq box12133_0_gram2_right_eq box12133_0_gram3_checked box12133_0_gram54_checked

def box12133_0_gram57 : Tree 12 := .split 0 0x0 1 8 (157739010438956) box12133_0_gram58 box12133_0_gram81
private theorem box12133_0_gram57_checked : box12133_0_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram56_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram57_run box12133_0_gram57_left_eq box12133_0_gram57_right_eq box12133_0_gram58_checked box12133_0_gram81_checked

def box12133_0_gram56 : Tree 12 := .split 0 0x0 1 10 (61246738316794) box12133_0_gram57 box12133_0_gram104
private theorem box12133_0_gram56_checked : box12133_0_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram55_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram56_run box12133_0_gram56_left_eq box12133_0_gram56_right_eq box12133_0_gram57_checked box12133_0_gram104_checked

def box12133_0_gram55 : Tree 12 := .split 0 0x0 4 8 (92857791537020) box12133_0_gram56 box12133_0_gram141
private theorem box12133_0_gram55_checked : box12133_0_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_0_gram55_run box12133_0_gram55_left_eq box12133_0_gram55_right_eq box12133_0_gram56_checked box12133_0_gram141_checked

def box12133_0_gram1 : Tree 12 := .split 0 0x0 1 8 (111320701832466) box12133_0_gram2 box12133_0_gram55
private theorem box12133_0_gram1_checked : box12133_0_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_0_gram1_run box12133_0_gram1_left_eq box12133_0_gram1_right_eq box12133_0_gram2_checked box12133_0_gram55_checked

def box12133_0_gram0 : Tree 12 := .split 14 0x2130612032102130321021303210213032102130321084b9b083b173 1 10 (108883598559678) box12133_0_gram1 box12133_0_gram142
private theorem box12133_0_gram0_checked : box12133_0_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_0_start = true :=
  Tree.checkToFrom_split_eq box12133_0_gram0_run box12133_0_gram0_left_eq box12133_0_gram0_right_eq box12133_0_gram1_checked box12133_0_gram142_checked

def box12133_0 : CoherenceTree 12 := .box box12133_0_gram0

theorem box12133_0_checked : box12133_0.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12133_0_gram0)
    box12133_0_start_eq box12133_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
