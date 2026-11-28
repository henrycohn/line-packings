module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram86
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram150
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram185
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram220
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram247
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram290
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram295
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram316
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram359
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram368
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram376
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram409
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram434
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram437
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram475
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram501
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram547
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram570
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram594
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram605
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram632
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram659
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram704
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram732
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram773
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram781
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.box12112_18_gram798

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_18_gram70 : Tree 12 := .split 0 0x0 2 8 (-161302494906259) box12112_18_gram71 box12112_18_gram86
private theorem box12112_18_gram70_checked : box12112_18_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram69_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram70_run box12112_18_gram70_left_eq box12112_18_gram70_right_eq box12112_18_gram71_checked box12112_18_gram86_checked

def box12112_18_gram184 : Tree 12 := .split 1 0x2130 3 6 (-7061931244108) box12112_18_gram185 box12112_18_gram220
private theorem box12112_18_gram184_checked : box12112_18_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram183_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram184_run box12112_18_gram184_left_eq box12112_18_gram184_right_eq box12112_18_gram185_checked box12112_18_gram220_checked

def box12112_18_gram183 : Tree 12 := .split 0 0x0 2 3 (50543171645467) box12112_18_gram184 box12112_18_gram247
private theorem box12112_18_gram183_checked : box12112_18_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram149_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram183_run box12112_18_gram183_left_eq box12112_18_gram183_right_eq box12112_18_gram184_checked box12112_18_gram247_checked

def box12112_18_gram149 : Tree 12 := .split 1 0x6130 2 8 (-161302494906259) box12112_18_gram150 box12112_18_gram183
private theorem box12112_18_gram149_checked : box12112_18_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram69_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram149_run box12112_18_gram149_left_eq box12112_18_gram149_right_eq box12112_18_gram150_checked box12112_18_gram183_checked

def box12112_18_gram69 : Tree 12 := .split 1 0x6032 3 6 (-30879648521717) box12112_18_gram70 box12112_18_gram149
private theorem box12112_18_gram69_checked : box12112_18_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram68_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram69_run box12112_18_gram69_left_eq box12112_18_gram69_right_eq box12112_18_gram70_checked box12112_18_gram149_checked

def box12112_18_gram68 : Tree 12 := .split 1 0x3280 2 3 (77768936429021) box12112_18_gram69 box12112_18_gram290
private theorem box12112_18_gram68_checked : box12112_18_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram67_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram68_run box12112_18_gram68_left_eq box12112_18_gram68_right_eq box12112_18_gram69_checked box12112_18_gram290_checked

def box12112_18_gram294 : Tree 12 := .split 0 0x0 2 3 (55621064630406) box12112_18_gram295 box12112_18_gram316
private theorem box12112_18_gram294_checked : box12112_18_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram293_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram294_run box12112_18_gram294_left_eq box12112_18_gram294_right_eq box12112_18_gram295_checked box12112_18_gram316_checked

def box12112_18_gram293 : Tree 12 := .split 1 0x7263 2 8 (-69312436210029) box12112_18_gram294 box12112_18_gram359
private theorem box12112_18_gram293_checked : box12112_18_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram292_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram293_run box12112_18_gram293_left_eq box12112_18_gram293_right_eq box12112_18_gram294_checked box12112_18_gram359_checked

def box12112_18_gram375 : Tree 12 := .split 2 0x61306032 3 6 (-7061931244108) box12112_18_gram376 box12112_18_gram409
private theorem box12112_18_gram375_checked : box12112_18_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram367_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram375_run box12112_18_gram375_left_eq box12112_18_gram375_right_eq box12112_18_gram376_checked box12112_18_gram409_checked

def box12112_18_gram367 : Tree 12 := .split 0 0x0 2 3 (55621064630406) box12112_18_gram368 box12112_18_gram375
private theorem box12112_18_gram367_checked : box12112_18_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram366_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram367_run box12112_18_gram367_left_eq box12112_18_gram367_right_eq box12112_18_gram368_checked box12112_18_gram375_checked

def box12112_18_gram366 : Tree 12 := .split 1 0x6130 2 8 (-69312436210029) box12112_18_gram367 box12112_18_gram434
private theorem box12112_18_gram366_checked : box12112_18_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram292_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram366_run box12112_18_gram366_left_eq box12112_18_gram366_right_eq box12112_18_gram367_checked box12112_18_gram434_checked

def box12112_18_gram292 : Tree 12 := .split 1 0x6032 3 6 (-30879648521717) box12112_18_gram293 box12112_18_gram366
private theorem box12112_18_gram292_checked : box12112_18_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram291_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram292_run box12112_18_gram292_left_eq box12112_18_gram292_right_eq box12112_18_gram293_checked box12112_18_gram366_checked

def box12112_18_gram291 : Tree 12 := .split 0 0x0 2 3 (87924722398899) box12112_18_gram292 box12112_18_gram437
private theorem box12112_18_gram291_checked : box12112_18_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram67_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram291_run box12112_18_gram291_left_eq box12112_18_gram291_right_eq box12112_18_gram292_checked box12112_18_gram437_checked

def box12112_18_gram67 : Tree 12 := .split 0 0x0 2 8 (-115307465558144) box12112_18_gram68 box12112_18_gram291
private theorem box12112_18_gram67_checked : box12112_18_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram67_run box12112_18_gram67_left_eq box12112_18_gram67_right_eq box12112_18_gram68_checked box12112_18_gram291_checked

def box12112_18_gram1 : Tree 12 := .split 0 0x0 3 6 (-78515083076935) box12112_18_gram2 box12112_18_gram67
private theorem box12112_18_gram1_checked : box12112_18_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram1_run box12112_18_gram1_left_eq box12112_18_gram1_right_eq box12112_18_gram2_checked box12112_18_gram67_checked

def box12112_18_gram546 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (40573503311110) box12112_18_gram547 box12112_18_gram570
private theorem box12112_18_gram546_checked : box12112_18_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram500_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram546_run box12112_18_gram546_left_eq box12112_18_gram546_right_eq box12112_18_gram547_checked box12112_18_gram570_checked

def box12112_18_gram500 : Tree 12 := .split 0 0x0 2 3 (50543171645467) box12112_18_gram501 box12112_18_gram546
private theorem box12112_18_gram500_checked : box12112_18_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram474_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram500_run box12112_18_gram500_left_eq box12112_18_gram500_right_eq box12112_18_gram501_checked box12112_18_gram546_checked

def box12112_18_gram474 : Tree 12 := .split 2 0x61306032 2 8 (-161302494906259) box12112_18_gram475 box12112_18_gram500
private theorem box12112_18_gram474_checked : box12112_18_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram473_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram474_run box12112_18_gram474_left_eq box12112_18_gram474_right_eq box12112_18_gram475_checked box12112_18_gram500_checked

def box12112_18_gram593 : Tree 12 := .split 1 0x6130 2 8 (-161302494906259) box12112_18_gram594 box12112_18_gram605
private theorem box12112_18_gram593_checked : box12112_18_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram473_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram593_run box12112_18_gram593_left_eq box12112_18_gram593_right_eq box12112_18_gram594_checked box12112_18_gram605_checked

def box12112_18_gram473 : Tree 12 := .split 0 0x0 3 6 (64391220588719) box12112_18_gram474 box12112_18_gram593
private theorem box12112_18_gram473_checked : box12112_18_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram472_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram473_run box12112_18_gram473_left_eq box12112_18_gram473_right_eq box12112_18_gram474_checked box12112_18_gram593_checked

def box12112_18_gram472 : Tree 12 := .split 1 0x3280 2 3 (77768936429021) box12112_18_gram473 box12112_18_gram632
private theorem box12112_18_gram472_checked : box12112_18_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram471_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram472_run box12112_18_gram472_left_eq box12112_18_gram472_right_eq box12112_18_gram473_checked box12112_18_gram632_checked

def box12112_18_gram658 : Tree 12 := .split 0 0x0 3 6 (64391220588719) box12112_18_gram659 box12112_18_gram704
private theorem box12112_18_gram658_checked : box12112_18_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram657_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram658_run box12112_18_gram658_left_eq box12112_18_gram658_right_eq box12112_18_gram659_checked box12112_18_gram704_checked

def box12112_18_gram731 : Tree 12 := .split 17 0x32102130421032102130321021303210213032102130612032104253603272302130 3 6 (64391220588719) box12112_18_gram732 box12112_18_gram773
private theorem box12112_18_gram731_checked : box12112_18_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram657_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram731_run box12112_18_gram731_left_eq box12112_18_gram731_right_eq box12112_18_gram732_checked box12112_18_gram773_checked

def box12112_18_gram657 : Tree 12 := .split 1 0x4285 2 3 (88093790883222) box12112_18_gram658 box12112_18_gram731
private theorem box12112_18_gram657_checked : box12112_18_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram471_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram657_run box12112_18_gram657_left_eq box12112_18_gram657_right_eq box12112_18_gram658_checked box12112_18_gram731_checked

def box12112_18_gram471 : Tree 12 := .split 0 0x0 2 8 (-115307465558144) box12112_18_gram472 box12112_18_gram657
private theorem box12112_18_gram471_checked : box12112_18_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram470_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram471_run box12112_18_gram471_left_eq box12112_18_gram471_right_eq box12112_18_gram472_checked box12112_18_gram657_checked

def box12112_18_gram780 : Tree 12 := .split 0 0x0 2 8 (-115307465558144) box12112_18_gram781 box12112_18_gram798
private theorem box12112_18_gram780_checked : box12112_18_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram470_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram780_run box12112_18_gram780_left_eq box12112_18_gram780_right_eq box12112_18_gram781_checked box12112_18_gram798_checked

def box12112_18_gram470 : Tree 12 := .split 0 0x0 3 6 (112026655143937) box12112_18_gram471 box12112_18_gram780
private theorem box12112_18_gram470_checked : box12112_18_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram470_run box12112_18_gram470_left_eq box12112_18_gram470_right_eq box12112_18_gram471_checked box12112_18_gram780_checked

def box12112_18_gram0 : Tree 12 := .split 4 0x3210b38740316320 3 6 (16755786033501) box12112_18_gram1 box12112_18_gram470
private theorem box12112_18_gram0_checked : box12112_18_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_start = true :=
  Tree.checkToFrom_split_eq box12112_18_gram0_run box12112_18_gram0_left_eq box12112_18_gram0_right_eq box12112_18_gram1_checked box12112_18_gram470_checked

def box12112_18 : CoherenceTree 12 := .box box12112_18_gram0

theorem box12112_18_checked : box12112_18.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (207112806300908, 207297524254374) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207297524254374)) (t := box12112_18_gram0)
    box12112_18_start_eq box12112_18_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
