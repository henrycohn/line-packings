module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06.box26365_6_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06.box26365_6_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06.box26365_6_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box06.box26365_6_gram70

/-! # Gram checks for row 26365 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_6_gram2 : Tree 12 := .split 2 0x32402140 2 9 (-159796477886777) box26365_6_gram3 box26365_6_gram30
private theorem box26365_6_gram2_checked : box26365_6_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram2_run box26365_6_gram2_left_eq box26365_6_gram2_right_eq box26365_6_gram3_checked box26365_6_gram30_checked

def box26365_6_gram1 : Tree 12 := .split 0 0x0 2 4 (-109603206743019) box26365_6_gram2 box26365_6_gram49
private theorem box26365_6_gram1_checked : box26365_6_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_6_gram1_run box26365_6_gram1_left_eq box26365_6_gram1_right_eq box26365_6_gram2_checked box26365_6_gram49_checked

def box26365_6_gram0 : Tree 12 := .split 6 0x9043b382b082608152618061 2 9 (-113219021286511) box26365_6_gram1 box26365_6_gram70
private theorem box26365_6_gram0_checked : box26365_6_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_6_start = true :=
  Tree.checkToFrom_split_eq box26365_6_gram0_run box26365_6_gram0_left_eq box26365_6_gram0_right_eq box26365_6_gram1_checked box26365_6_gram70_checked

def box26365_6 : CoherenceTree 12 := .box box26365_6_gram0

theorem box26365_6_checked : box26365_6.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box26365_6_gram0)
    box26365_6_start_eq box26365_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
