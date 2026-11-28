module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box13.box21110_13_gram114

/-! # Gram checks for row 21110 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21110_13_gram13 : Tree 12 := .split 29 0x96409076964090769640907696409076964063409076605276216521964061409076654360527621652196406340614060526521654363406140 1 2 (79130168023883) box21110_13_gram14 box21110_13_gram17
private theorem box21110_13_gram13_checked : box21110_13_gram13.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box21110_13_gram13_run box21110_13_gram13_left_eq box21110_13_gram13_right_eq box21110_13_gram14_checked box21110_13_gram17_checked

def box21110_13_gram22 : Tree 12 := .split 32 0x90769640907696409076964090769640907660527621652196406340614090766543605263406543605276216521964063406140605265216543634061407120 1 2 (79130168023883) box21110_13_gram23 box21110_13_gram26
private theorem box21110_13_gram22_checked : box21110_13_gram22.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box21110_13_gram22_run box21110_13_gram22_left_eq box21110_13_gram22_right_eq box21110_13_gram23_checked box21110_13_gram26_checked

def box21110_13_gram12 : Tree 12 := .split 10 0xa0519041a1549132927392537321532171203210 0 7 (159217154929443) box21110_13_gram13 box21110_13_gram22
private theorem box21110_13_gram12_checked : box21110_13_gram12.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box21110_13_gram12_run box21110_13_gram12_left_eq box21110_13_gram12_right_eq box21110_13_gram13_checked box21110_13_gram22_checked

def box21110_13_gram10 : Tree 12 := .split 0 0x0 1 2 (71632725077208) box21110_13_gram11 box21110_13_gram12
private theorem box21110_13_gram10_checked : box21110_13_gram10.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_13_gram10_run box21110_13_gram10_left_eq box21110_13_gram10_right_eq box21110_13_gram11_checked box21110_13_gram12_checked

def box21110_13_gram6 : Tree 12 := .split 3 0x541021535021 0 7 (149268588748217) box21110_13_gram7 box21110_13_gram10
private theorem box21110_13_gram6_checked : box21110_13_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_13_gram6_run box21110_13_gram6_left_eq box21110_13_gram6_right_eq box21110_13_gram7_checked box21110_13_gram10_checked

def box21110_13_gram5 : Tree 12 := .split 0 0x0 1 2 (86627610970558) box21110_13_gram6 box21110_13_gram33
private theorem box21110_13_gram5_checked : box21110_13_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_13_gram5_run box21110_13_gram5_left_eq box21110_13_gram5_right_eq box21110_13_gram6_checked box21110_13_gram33_checked

def box21110_13_gram46 : Tree 12 := .split 24 0x654360526521634061406543605263406543605265216340614060529054654396426340541092535321502142103210 0 7 (179114287291895) box21110_13_gram47 box21110_13_gram58
private theorem box21110_13_gram46_checked : box21110_13_gram46.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box21110_13_gram46_run box21110_13_gram46_left_eq box21110_13_gram46_right_eq box21110_13_gram47_checked box21110_13_gram58_checked

def box21110_13_gram44 : Tree 12 := .split 0 0x0 1 2 (71632725077208) box21110_13_gram45 box21110_13_gram46
private theorem box21110_13_gram44_checked : box21110_13_gram44.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box21110_13_gram44_run box21110_13_gram44_left_eq box21110_13_gram44_right_eq box21110_13_gram45_checked box21110_13_gram46_checked

def box21110_13_gram72 : Tree 12 := .split 3 0x845365438532 1 2 (79130168023883) box21110_13_gram73 box21110_13_gram76
private theorem box21110_13_gram72_checked : box21110_13_gram72.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram71_left = true :=
  Tree.checkToFrom_split_eq box21110_13_gram72_run box21110_13_gram72_left_eq box21110_13_gram72_right_eq box21110_13_gram73_checked box21110_13_gram76_checked

def box21110_13_gram83 : Tree 12 := .split 16 0x8132827161406052813282718453654381328271634060528532654363407120 1 2 (79130168023883) box21110_13_gram84 box21110_13_gram87
private theorem box21110_13_gram83_checked : box21110_13_gram83.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram71_right = true :=
  Tree.checkToFrom_split_eq box21110_13_gram83_run box21110_13_gram83_left_eq box21110_13_gram83_right_eq box21110_13_gram84_checked box21110_13_gram87_checked

def box21110_13_gram71 : Tree 12 := .split 4 0x5410532150213210 0 7 (199011419654347) box21110_13_gram72 box21110_13_gram83
private theorem box21110_13_gram71_checked : box21110_13_gram71.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box21110_13_gram71_run box21110_13_gram71_left_eq box21110_13_gram71_right_eq box21110_13_gram72_checked box21110_13_gram83_checked

def box21110_13_gram69 : Tree 12 := .split 0 0x0 1 2 (71632725077208) box21110_13_gram70 box21110_13_gram71
private theorem box21110_13_gram69_checked : box21110_13_gram69.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box21110_13_gram69_run box21110_13_gram69_left_eq box21110_13_gram69_right_eq box21110_13_gram70_checked box21110_13_gram71_checked

def box21110_13_gram43 : Tree 12 := .split 1 0x2153 0 7 (189062853473121) box21110_13_gram44 box21110_13_gram69
private theorem box21110_13_gram43_checked : box21110_13_gram43.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box21110_13_gram43_run box21110_13_gram43_left_eq box21110_13_gram43_right_eq box21110_13_gram44_checked box21110_13_gram69_checked

def box21110_13_gram95 : Tree 12 := .split 0 0x0 1 2 (96637891140012) box21110_13_gram96 box21110_13_gram103
private theorem box21110_13_gram95_checked : box21110_13_gram95.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram94_left = true :=
  Tree.checkToFrom_split_eq box21110_13_gram95_run box21110_13_gram95_left_eq box21110_13_gram95_right_eq box21110_13_gram96_checked box21110_13_gram103_checked

def box21110_13_gram106 : Tree 12 := .split 0 0x0 1 2 (96637891140012) box21110_13_gram107 box21110_13_gram114
private theorem box21110_13_gram106_checked : box21110_13_gram106.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram94_right = true :=
  Tree.checkToFrom_split_eq box21110_13_gram106_run box21110_13_gram106_left_eq box21110_13_gram106_right_eq box21110_13_gram107_checked box21110_13_gram114_checked

def box21110_13_gram94 : Tree 12 := .split 4 0x8471213071203210 0 7 (189062853473121) box21110_13_gram95 box21110_13_gram106
private theorem box21110_13_gram94_checked : box21110_13_gram94.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box21110_13_gram94_run box21110_13_gram94_left_eq box21110_13_gram94_right_eq box21110_13_gram95_checked box21110_13_gram106_checked

def box21110_13_gram42 : Tree 12 := .split 0 0x0 1 2 (86627610970558) box21110_13_gram43 box21110_13_gram94
private theorem box21110_13_gram42_checked : box21110_13_gram42.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_13_gram42_run box21110_13_gram42_left_eq box21110_13_gram42_right_eq box21110_13_gram43_checked box21110_13_gram94_checked

def box21110_13_gram4 : Tree 12 := .split 2 0x21303210 0 7 (169165721110669) box21110_13_gram5 box21110_13_gram42
private theorem box21110_13_gram4_checked : box21110_13_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_13_gram4_run box21110_13_gram4_left_eq box21110_13_gram4_right_eq box21110_13_gram5_checked box21110_13_gram42_checked

def box21110_13_gram0 : Tree 12 := .split 8 0x21539043853132602130542063103210 0 7 (129371456385766) box21110_13_gram1 box21110_13_gram4
private theorem box21110_13_gram0_checked : box21110_13_gram0.checkToFrom row21110Orientation.signs (fun _ => false) box21110_13_start = true :=
  Tree.checkToFrom_split_eq box21110_13_gram0_run box21110_13_gram0_left_eq box21110_13_gram0_right_eq box21110_13_gram1_checked box21110_13_gram4_checked

def box21110_13 : CoherenceTree 12 := .box box21110_13_gram0

theorem box21110_13_checked : box21110_13.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21110Pattern) (s := row21110Orientation.signs) (cuts := row21110Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box21110_13_gram0)
    box21110_13_start_eq box21110_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
