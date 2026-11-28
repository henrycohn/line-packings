module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box09.box21110_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box09.box21110_9_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box09.box21110_9_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box09.box21110_9_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box09.box21110_9_gram42

/-! # Gram checks for row 21110 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21110_9_gram23 : Tree 12 := .split 4 0x5410925353215021 0 7 (187570041341700) box21110_9_gram24 box21110_9_gram33
private theorem box21110_9_gram23_checked : box21110_9_gram23.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box21110_9_gram23_run box21110_9_gram23_left_eq box21110_9_gram23_right_eq box21110_9_gram24_checked box21110_9_gram33_checked

def box21110_9_gram22 : Tree 12 := .split 0 0x0 1 2 (83508573173160) box21110_9_gram23 box21110_9_gram42
private theorem box21110_9_gram22_checked : box21110_9_gram22.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_9_gram22_run box21110_9_gram22_left_eq box21110_9_gram22_right_eq box21110_9_gram23_checked box21110_9_gram42_checked

def box21110_9_gram4 : Tree 12 := .split 1 0x2130 0 7 (167657840475559) box21110_9_gram5 box21110_9_gram22
private theorem box21110_9_gram4_checked : box21110_9_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_9_gram4_run box21110_9_gram4_left_eq box21110_9_gram4_right_eq box21110_9_gram5_checked box21110_9_gram22_checked

def box21110_9_gram0 : Tree 12 := .split 11 0x54323210215390438531426032606340213063103210 0 7 (127833438743278) box21110_9_gram1 box21110_9_gram4
private theorem box21110_9_gram0_checked : box21110_9_gram0.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_start = true :=
  Tree.checkToFrom_split_eq box21110_9_gram0_run box21110_9_gram0_left_eq box21110_9_gram0_right_eq box21110_9_gram1_checked box21110_9_gram4_checked

def box21110_9 : CoherenceTree 12 := .box box21110_9_gram0

theorem box21110_9_checked : box21110_9.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21110Pattern) (s := row21110Orientation.signs) (cuts := row21110Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21110_9_gram0)
    box21110_9_start_eq box21110_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
