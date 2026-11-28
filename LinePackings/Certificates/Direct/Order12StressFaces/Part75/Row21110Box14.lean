module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram7
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram113
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram118
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram125
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram132
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram137
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box14.box21110_14_gram144

/-! # Gram checks for row 21110 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21110_14_gram15 : Tree 12 := .split 2 0x65436340 1 2 (79948610035478) box21110_14_gram16 box21110_14_gram21
private theorem box21110_14_gram15_checked : box21110_14_gram15.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box21110_14_gram15_run box21110_14_gram15_left_eq box21110_14_gram15_right_eq box21110_14_gram16_checked box21110_14_gram21_checked

def box21110_14_gram28 : Tree 12 := .split 23 0x90769640907696409076964090769640605276216521614065436052652163406140605265216543634061407120 1 2 (79948610035478) box21110_14_gram29 box21110_14_gram36
private theorem box21110_14_gram28_checked : box21110_14_gram28.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram28_run box21110_14_gram28_left_eq box21110_14_gram28_right_eq box21110_14_gram29_checked box21110_14_gram36_checked

def box21110_14_gram14 : Tree 12 := .split 8 0x90419132927392537321532171203210 0 7 (159587550412073) box21110_14_gram15 box21110_14_gram28
private theorem box21110_14_gram14_checked : box21110_14_gram14.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram14_run box21110_14_gram14_left_eq box21110_14_gram14_right_eq box21110_14_gram15_checked box21110_14_gram28_checked

def box21110_14_gram12 : Tree 12 := .split 0 0x0 1 2 (72483387262767) box21110_14_gram13 box21110_14_gram14
private theorem box21110_14_gram12_checked : box21110_14_gram12.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram12_run box21110_14_gram12_left_eq box21110_14_gram12_right_eq box21110_14_gram13_checked box21110_14_gram14_checked

def box21110_14_gram6 : Tree 12 := .split 2 0x54105021 0 7 (149639176145987) box21110_14_gram7 box21110_14_gram12
private theorem box21110_14_gram6_checked : box21110_14_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_14_gram6_run box21110_14_gram6_left_eq box21110_14_gram6_right_eq box21110_14_gram7_checked box21110_14_gram12_checked

def box21110_14_gram45 : Tree 12 := .split 4 0x6540614060727621 1 2 (97394315971239) box21110_14_gram46 box21110_14_gram53
private theorem box21110_14_gram45_checked : box21110_14_gram45.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram45_run box21110_14_gram45_left_eq box21110_14_gram45_right_eq box21110_14_gram46_checked box21110_14_gram53_checked

def box21110_14_gram43 : Tree 12 := .split 20 0x71329041823142315021541032109132213032109273925373215321213071203210502121303210 0 7 (149639176145987) box21110_14_gram44 box21110_14_gram45
private theorem box21110_14_gram43_checked : box21110_14_gram43.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram43_run box21110_14_gram43_left_eq box21110_14_gram43_right_eq box21110_14_gram44_checked box21110_14_gram45_checked

def box21110_14_gram5 : Tree 12 := .split 0 0x0 1 2 (87413832808190) box21110_14_gram6 box21110_14_gram43
private theorem box21110_14_gram5_checked : box21110_14_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_14_gram5_run box21110_14_gram5_left_eq box21110_14_gram5_right_eq box21110_14_gram6_checked box21110_14_gram43_checked

def box21110_14_gram70 : Tree 12 := .split 3 0x845365438532 1 2 (79948610035478) box21110_14_gram71 box21110_14_gram74
private theorem box21110_14_gram70_checked : box21110_14_gram70.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram70_run box21110_14_gram70_left_eq box21110_14_gram70_right_eq box21110_14_gram71_checked box21110_14_gram74_checked

def box21110_14_gram58 : Tree 12 := .split 4 0x5410532150213210 0 7 (179484298944246) box21110_14_gram59 box21110_14_gram70
private theorem box21110_14_gram58_checked : box21110_14_gram58.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram58_run box21110_14_gram58_left_eq box21110_14_gram58_right_eq box21110_14_gram59_checked box21110_14_gram70_checked

def box21110_14_gram56 : Tree 12 := .split 0 0x0 1 2 (72483387262767) box21110_14_gram57 box21110_14_gram58
private theorem box21110_14_gram56_checked : box21110_14_gram56.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box21110_14_gram56_run box21110_14_gram56_left_eq box21110_14_gram56_right_eq box21110_14_gram57_checked box21110_14_gram58_checked

def box21110_14_gram84 : Tree 12 := .split 3 0x845365436140 1 2 (79948610035478) box21110_14_gram85 box21110_14_gram90
private theorem box21110_14_gram84_checked : box21110_14_gram84.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box21110_14_gram84_run box21110_14_gram84_left_eq box21110_14_gram84_right_eq box21110_14_gram85_checked box21110_14_gram90_checked

def box21110_14_gram97 : Tree 12 := .split 2 0x84536543 1 2 (79948610035478) box21110_14_gram98 box21110_14_gram103
private theorem box21110_14_gram97_checked : box21110_14_gram97.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram97_run box21110_14_gram97_left_eq box21110_14_gram97_right_eq box21110_14_gram98_checked box21110_14_gram103_checked

def box21110_14_gram83 : Tree 12 := .split 4 0x5410852153215021 0 7 (199381047476419) box21110_14_gram84 box21110_14_gram97
private theorem box21110_14_gram83_checked : box21110_14_gram83.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram81_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram83_run box21110_14_gram83_left_eq box21110_14_gram83_right_eq box21110_14_gram84_checked box21110_14_gram97_checked

def box21110_14_gram81 : Tree 12 := .split 0 0x0 1 2 (72483387262767) box21110_14_gram82 box21110_14_gram83
private theorem box21110_14_gram81_checked : box21110_14_gram81.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram81_run box21110_14_gram81_left_eq box21110_14_gram81_right_eq box21110_14_gram82_checked box21110_14_gram83_checked

def box21110_14_gram55 : Tree 12 := .split 0 0x0 0 7 (189432673210333) box21110_14_gram56 box21110_14_gram81
private theorem box21110_14_gram55_checked : box21110_14_gram55.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box21110_14_gram55_run box21110_14_gram55_left_eq box21110_14_gram55_right_eq box21110_14_gram56_checked box21110_14_gram81_checked

def box21110_14_gram112 : Tree 12 := .split 14 0x90419132927392536542604254314231732153215021712042103210 0 7 (179484298944246) box21110_14_gram113 box21110_14_gram118
private theorem box21110_14_gram112_checked : box21110_14_gram112.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram111_left = true :=
  Tree.checkToFrom_split_eq box21110_14_gram112_run box21110_14_gram112_left_eq box21110_14_gram112_right_eq box21110_14_gram113_checked box21110_14_gram118_checked

def box21110_14_gram111 : Tree 12 := .split 0 0x0 1 2 (97394315971239) box21110_14_gram112 box21110_14_gram125
private theorem box21110_14_gram111_checked : box21110_14_gram111.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram110_left = true :=
  Tree.checkToFrom_split_eq box21110_14_gram111_run box21110_14_gram111_left_eq box21110_14_gram111_right_eq box21110_14_gram112_checked box21110_14_gram125_checked

def box21110_14_gram131 : Tree 12 := .split 2 0x50213210 0 7 (199381047476419) box21110_14_gram132 box21110_14_gram137
private theorem box21110_14_gram131_checked : box21110_14_gram131.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram130_left = true :=
  Tree.checkToFrom_split_eq box21110_14_gram131_run box21110_14_gram131_left_eq box21110_14_gram131_right_eq box21110_14_gram132_checked box21110_14_gram137_checked

def box21110_14_gram130 : Tree 12 := .split 1 0x7320 1 2 (97394315971239) box21110_14_gram131 box21110_14_gram144
private theorem box21110_14_gram130_checked : box21110_14_gram130.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram110_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram130_run box21110_14_gram130_left_eq box21110_14_gram130_right_eq box21110_14_gram131_checked box21110_14_gram144_checked

def box21110_14_gram110 : Tree 12 := .split 11 0x65402130541032108421502121304210321021303210 0 7 (189432673210333) box21110_14_gram111 box21110_14_gram130
private theorem box21110_14_gram110_checked : box21110_14_gram110.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram110_run box21110_14_gram110_left_eq box21110_14_gram110_right_eq box21110_14_gram111_checked box21110_14_gram130_checked

def box21110_14_gram54 : Tree 12 := .split 0 0x0 1 2 (87413832808190) box21110_14_gram55 box21110_14_gram110
private theorem box21110_14_gram54_checked : box21110_14_gram54.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram54_run box21110_14_gram54_left_eq box21110_14_gram54_right_eq box21110_14_gram55_checked box21110_14_gram110_checked

def box21110_14_gram4 : Tree 12 := .split 5 0x21303210215321303210 0 7 (169535924678160) box21110_14_gram5 box21110_14_gram54
private theorem box21110_14_gram4_checked : box21110_14_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_14_gram4_run box21110_14_gram4_left_eq box21110_14_gram4_right_eq box21110_14_gram5_checked box21110_14_gram54_checked

def box21110_14_gram0 : Tree 12 := .split 4 0x9043853154206310 0 7 (129742427613814) box21110_14_gram1 box21110_14_gram4
private theorem box21110_14_gram0_checked : box21110_14_gram0.checkToFrom row21110Orientation.signs (fun _ => false) box21110_14_start = true :=
  Tree.checkToFrom_split_eq box21110_14_gram0_run box21110_14_gram0_left_eq box21110_14_gram0_right_eq box21110_14_gram1_checked box21110_14_gram4_checked

def box21110_14 : CoherenceTree 12 := .box box21110_14_gram0

theorem box21110_14_checked : box21110_14.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21110Pattern) (s := row21110Orientation.signs) (cuts := row21110Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box21110_14_gram0)
    box21110_14_start_eq box21110_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
