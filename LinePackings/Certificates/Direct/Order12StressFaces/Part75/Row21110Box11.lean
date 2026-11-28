module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11.box21110_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11.box21110_11_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11.box21110_11_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11.box21110_11_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11.box21110_11_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11.box21110_11_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11.box21110_11_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11.box21110_11_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11.box21110_11_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box11.box21110_11_gram66

/-! # Gram checks for row 21110 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21110_11_gram6 : Tree 12 := .split 11 0x54103210215353215021321021535321321021533210 0 7 (148514885456775) box21110_11_gram7 box21110_11_gram10
private theorem box21110_11_gram6_checked : box21110_11_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_11_gram6_run box21110_11_gram6_left_eq box21110_11_gram6_right_eq box21110_11_gram7_checked box21110_11_gram10_checked

def box21110_11_gram5 : Tree 12 := .split 0 0x0 1 2 (85062988361073) box21110_11_gram6 box21110_11_gram21
private theorem box21110_11_gram5_checked : box21110_11_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_11_gram5_run box21110_11_gram5_left_eq box21110_11_gram5_right_eq box21110_11_gram6_checked box21110_11_gram21_checked

def box21110_11_gram45 : Tree 12 := .split 9 0x845365438532827154105321502171203210 0 7 (198270075927551) box21110_11_gram46 box21110_11_gram51
private theorem box21110_11_gram45_checked : box21110_11_gram45.checkToFrom row21110Orientation.signs (fun _ => false) box21110_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box21110_11_gram45_run box21110_11_gram45_left_eq box21110_11_gram45_right_eq box21110_11_gram46_checked box21110_11_gram51_checked

def box21110_11_gram43 : Tree 12 := .split 0 0x0 1 2 (69939485011014) box21110_11_gram44 box21110_11_gram45
private theorem box21110_11_gram43_checked : box21110_11_gram43.checkToFrom row21110Orientation.signs (fun _ => false) box21110_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box21110_11_gram43_run box21110_11_gram43_left_eq box21110_11_gram43_right_eq box21110_11_gram44_checked box21110_11_gram45_checked

def box21110_11_gram29 : Tree 12 := .split 3 0x925353213210 0 7 (188319037833396) box21110_11_gram30 box21110_11_gram43
private theorem box21110_11_gram29_checked : box21110_11_gram29.checkToFrom row21110Orientation.signs (fun _ => false) box21110_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box21110_11_gram29_run box21110_11_gram29_left_eq box21110_11_gram29_right_eq box21110_11_gram30_checked box21110_11_gram43_checked

def box21110_11_gram56 : Tree 12 := .split 11 0x65402130541032105021213032108471213071203210 0 7 (188319037833396) box21110_11_gram57 box21110_11_gram66
private theorem box21110_11_gram56_checked : box21110_11_gram56.checkToFrom row21110Orientation.signs (fun _ => false) box21110_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box21110_11_gram56_run box21110_11_gram56_left_eq box21110_11_gram56_right_eq box21110_11_gram57_checked box21110_11_gram66_checked

def box21110_11_gram28 : Tree 12 := .split 0 0x0 1 2 (85062988361073) box21110_11_gram29 box21110_11_gram56
private theorem box21110_11_gram28_checked : box21110_11_gram28.checkToFrom row21110Orientation.signs (fun _ => false) box21110_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_11_gram28_run box21110_11_gram28_left_eq box21110_11_gram28_right_eq box21110_11_gram29_checked box21110_11_gram56_checked

def box21110_11_gram4 : Tree 12 := .split 4 0x2130321021532130 0 7 (168416961645086) box21110_11_gram5 box21110_11_gram28
private theorem box21110_11_gram4_checked : box21110_11_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_11_gram4_run box21110_11_gram4_left_eq box21110_11_gram4_right_eq box21110_11_gram5_checked box21110_11_gram28_checked

def box21110_11_gram0 : Tree 12 := .split 5 0x90438531614054206310 0 7 (128612809268465) box21110_11_gram1 box21110_11_gram4
private theorem box21110_11_gram0_checked : box21110_11_gram0.checkToFrom row21110Orientation.signs (fun _ => false) box21110_11_start = true :=
  Tree.checkToFrom_split_eq box21110_11_gram0_run box21110_11_gram0_left_eq box21110_11_gram0_right_eq box21110_11_gram1_checked box21110_11_gram4_checked

def box21110_11 : CoherenceTree 12 := .box box21110_11_gram0

theorem box21110_11_checked : box21110_11.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21110Pattern) (s := row21110Orientation.signs) (cuts := row21110Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box21110_11_gram0)
    box21110_11_start_eq box21110_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
