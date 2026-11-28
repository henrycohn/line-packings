module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram146
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram171
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram190
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram193
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram236
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram263
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram293
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram310
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram345
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram374
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram420
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram453
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram479
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.box12112_6_gram496

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_6_gram145 : Tree 12 := .split 0 0x0 2 3 (47158011418269) box12112_6_gram146 box12112_6_gram171
private theorem box12112_6_gram145_checked : box12112_6_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram111_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram145_run box12112_6_gram145_left_eq box12112_6_gram145_right_eq box12112_6_gram146_checked box12112_6_gram171_checked

def box12112_6_gram111 : Tree 12 := .split 1 0x6130 2 8 (-158017747898744) box12112_6_gram112 box12112_6_gram145
private theorem box12112_6_gram111_checked : box12112_6_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram57_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram111_run box12112_6_gram111_left_eq box12112_6_gram111_right_eq box12112_6_gram112_checked box12112_6_gram145_checked

def box12112_6_gram57 : Tree 12 := .split 1 0x6032 3 6 (-36448912969870) box12112_6_gram58 box12112_6_gram111
private theorem box12112_6_gram57_checked : box12112_6_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram56_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram57_run box12112_6_gram57_left_eq box12112_6_gram57_right_eq box12112_6_gram58_checked box12112_6_gram111_checked

def box12112_6_gram56 : Tree 12 := .split 1 0x3280 2 3 (77487757679896) box12112_6_gram57 box12112_6_gram190
private theorem box12112_6_gram56_checked : box12112_6_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram55_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram56_run box12112_6_gram56_left_eq box12112_6_gram56_right_eq box12112_6_gram57_checked box12112_6_gram190_checked

def box12112_6_gram192 : Tree 12 := .split 1 0x6032 3 6 (-36448912969870) box12112_6_gram193 box12112_6_gram236
private theorem box12112_6_gram192_checked : box12112_6_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram191_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram192_run box12112_6_gram192_left_eq box12112_6_gram192_right_eq box12112_6_gram193_checked box12112_6_gram236_checked

def box12112_6_gram191 : Tree 12 := .split 0 0x0 2 3 (83057140414068) box12112_6_gram192 box12112_6_gram263
private theorem box12112_6_gram191_checked : box12112_6_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram55_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram191_run box12112_6_gram191_left_eq box12112_6_gram191_right_eq box12112_6_gram192_checked box12112_6_gram263_checked

def box12112_6_gram55 : Tree 12 := .split 0 0x0 2 8 (-110954586984710) box12112_6_gram56 box12112_6_gram191
private theorem box12112_6_gram55_checked : box12112_6_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram55_run box12112_6_gram55_left_eq box12112_6_gram55_right_eq box12112_6_gram56_checked box12112_6_gram191_checked

def box12112_6_gram1 : Tree 12 := .split 0 0x0 3 6 (-84754877326399) box12112_6_gram2 box12112_6_gram55
private theorem box12112_6_gram1_checked : box12112_6_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram1_run box12112_6_gram1_left_eq box12112_6_gram1_right_eq box12112_6_gram2_checked box12112_6_gram55_checked

def box12112_6_gram292 : Tree 12 := .split 2 0x61306032 2 8 (-158017747898744) box12112_6_gram293 box12112_6_gram310
private theorem box12112_6_gram292_checked : box12112_6_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram291_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram292_run box12112_6_gram292_left_eq box12112_6_gram292_right_eq box12112_6_gram293_checked box12112_6_gram310_checked

def box12112_6_gram291 : Tree 12 := .split 0 0x0 3 6 (60163015743189) box12112_6_gram292 box12112_6_gram345
private theorem box12112_6_gram291_checked : box12112_6_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram290_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram291_run box12112_6_gram291_left_eq box12112_6_gram291_right_eq box12112_6_gram292_checked box12112_6_gram345_checked

def box12112_6_gram290 : Tree 12 := .split 1 0x3280 2 3 (77487757679896) box12112_6_gram291 box12112_6_gram374
private theorem box12112_6_gram290_checked : box12112_6_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram289_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram290_run box12112_6_gram290_left_eq box12112_6_gram290_right_eq box12112_6_gram291_checked box12112_6_gram374_checked

def box12112_6_gram419 : Tree 12 := .split 0 0x0 2 3 (83223302190753) box12112_6_gram420 box12112_6_gram453
private theorem box12112_6_gram419_checked : box12112_6_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram289_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram419_run box12112_6_gram419_left_eq box12112_6_gram419_right_eq box12112_6_gram420_checked box12112_6_gram453_checked

def box12112_6_gram289 : Tree 12 := .split 0 0x0 2 8 (-110954586984710) box12112_6_gram290 box12112_6_gram419
private theorem box12112_6_gram289_checked : box12112_6_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram288_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram289_run box12112_6_gram289_left_eq box12112_6_gram289_right_eq box12112_6_gram290_checked box12112_6_gram419_checked

def box12112_6_gram478 : Tree 12 := .split 0 0x0 2 8 (-110954586984710) box12112_6_gram479 box12112_6_gram496
private theorem box12112_6_gram478_checked : box12112_6_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram288_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram478_run box12112_6_gram478_left_eq box12112_6_gram478_right_eq box12112_6_gram479_checked box12112_6_gram496_checked

def box12112_6_gram288 : Tree 12 := .split 0 0x0 3 6 (108468980099719) box12112_6_gram289 box12112_6_gram478
private theorem box12112_6_gram288_checked : box12112_6_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram288_run box12112_6_gram288_left_eq box12112_6_gram288_right_eq box12112_6_gram289_checked box12112_6_gram478_checked

def box12112_6_gram0 : Tree 12 := .split 2 0xb3874031 3 6 (11857051386660) box12112_6_gram1 box12112_6_gram288
private theorem box12112_6_gram0_checked : box12112_6_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_start = true :=
  Tree.checkToFrom_split_eq box12112_6_gram0_run box12112_6_gram0_left_eq box12112_6_gram0_right_eq box12112_6_gram1_checked box12112_6_gram288_checked

def box12112_6 : CoherenceTree 12 := .box box12112_6_gram0

theorem box12112_6_checked : box12112_6.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (204896190859312, 205080908812778) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205080908812778)) (t := box12112_6_gram0)
    box12112_6_start_eq box12112_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
