module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.box26365_9_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.box26365_9_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.box26365_9_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.box26365_9_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.box26365_9_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.box26365_9_gram92

/-! # Gram checks for row 26365 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_9_gram5 : Tree 12 := .split 0 0x0 2 9 (-184461637789601) box26365_9_gram6 box26365_9_gram21
private theorem box26365_9_gram5_checked : box26365_9_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram5_run box26365_9_gram5_left_eq box26365_9_gram5_right_eq box26365_9_gram6_checked box26365_9_gram21_checked

def box26365_9_gram3 : Tree 12 := .split 0 0x0 2 4 (-142169309968577) box26365_9_gram4 box26365_9_gram5
private theorem box26365_9_gram3_checked : box26365_9_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram3_run box26365_9_gram3_left_eq box26365_9_gram3_right_eq box26365_9_gram4_checked box26365_9_gram5_checked

def box26365_9_gram2 : Tree 12 := .split 3 0x843232402140 2 9 (-161441033371360) box26365_9_gram3 box26365_9_gram40
private theorem box26365_9_gram2_checked : box26365_9_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram2_run box26365_9_gram2_left_eq box26365_9_gram2_right_eq box26365_9_gram3_checked box26365_9_gram40_checked

def box26365_9_gram1 : Tree 12 := .split 0 0x0 2 4 (-108546393069173) box26365_9_gram2 box26365_9_gram67
private theorem box26365_9_gram1_checked : box26365_9_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram1_run box26365_9_gram1_left_eq box26365_9_gram1_right_eq box26365_9_gram2_checked box26365_9_gram67_checked

def box26365_9_gram0 : Tree 12 := .split 9 0x2160a39454939043b3826381608152618061 2 9 (-115399824534878) box26365_9_gram1 box26365_9_gram92
private theorem box26365_9_gram0_checked : box26365_9_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_start = true :=
  Tree.checkToFrom_split_eq box26365_9_gram0_run box26365_9_gram0_left_eq box26365_9_gram0_right_eq box26365_9_gram1_checked box26365_9_gram92_checked

def box26365_9 : CoherenceTree 12 := .box box26365_9_gram0

theorem box26365_9_checked : box26365_9.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box26365_9_gram0)
    box26365_9_start_eq box26365_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
