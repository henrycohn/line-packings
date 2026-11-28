module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram136
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram169
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram206
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram221
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram224
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram263
public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.box12133_9_gram264

/-! # Gram checks for row 12133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12133_9_gram29 : Tree 12 := .split 0 0x0 1 8 (72551732516032) box12133_9_gram30 box12133_9_gram41
private theorem box12133_9_gram29_checked : box12133_9_gram29.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram29_run box12133_9_gram29_left_eq box12133_9_gram29_right_eq box12133_9_gram30_checked box12133_9_gram41_checked

def box12133_9_gram3 : Tree 12 := .split 1 0x4081 1 10 (69358615698395) box12133_9_gram4 box12133_9_gram29
private theorem box12133_9_gram3_checked : box12133_9_gram3.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram3_run box12133_9_gram3_left_eq box12133_9_gram3_right_eq box12133_9_gram4_checked box12133_9_gram29_checked

def box12133_9_gram2 : Tree 12 := .split 0 0x0 4 8 (99932984032999) box12133_9_gram3 box12133_9_gram78
private theorem box12133_9_gram2_checked : box12133_9_gram2.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram2_run box12133_9_gram2_left_eq box12133_9_gram2_right_eq box12133_9_gram3_checked box12133_9_gram78_checked

def box12133_9_gram82 : Tree 12 := .split 0 0x0 4 8 (61625195447456) box12133_9_gram83 box12133_9_gram122
private theorem box12133_9_gram82_checked : box12133_9_gram82.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram82_run box12133_9_gram82_left_eq box12133_9_gram82_right_eq box12133_9_gram83_checked box12133_9_gram122_checked

def box12133_9_gram135 : Tree 12 := .split 1 0x8431 4 8 (65426714899990) box12133_9_gram136 box12133_9_gram145
private theorem box12133_9_gram135_checked : box12133_9_gram135.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram81_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram135_run box12133_9_gram135_left_eq box12133_9_gram135_right_eq box12133_9_gram136_checked box12133_9_gram145_checked

def box12133_9_gram81 : Tree 12 := .split 0 0x0 1 8 (162505405643904) box12133_9_gram82 box12133_9_gram135
private theorem box12133_9_gram81_checked : box12133_9_gram81.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram80_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram81_run box12133_9_gram81_left_eq box12133_9_gram81_right_eq box12133_9_gram82_checked box12133_9_gram135_checked

def box12133_9_gram168 : Tree 12 := .split 0 0x0 1 8 (162505405643904) box12133_9_gram169 box12133_9_gram206
private theorem box12133_9_gram168_checked : box12133_9_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram80_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram168_run box12133_9_gram168_left_eq box12133_9_gram168_right_eq box12133_9_gram169_checked box12133_9_gram206_checked

def box12133_9_gram80 : Tree 12 := .split 0 0x0 1 10 (69358615698395) box12133_9_gram81 box12133_9_gram168
private theorem box12133_9_gram80_checked : box12133_9_gram80.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram79_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram80_run box12133_9_gram80_left_eq box12133_9_gram80_right_eq box12133_9_gram81_checked box12133_9_gram168_checked

def box12133_9_gram79 : Tree 12 := .split 0 0x0 4 8 (99932984032999) box12133_9_gram80 box12133_9_gram221
private theorem box12133_9_gram79_checked : box12133_9_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram79_run box12133_9_gram79_left_eq box12133_9_gram79_right_eq box12133_9_gram80_checked box12133_9_gram221_checked

def box12133_9_gram1 : Tree 12 := .split 0 0x0 1 8 (117528569079968) box12133_9_gram2 box12133_9_gram79
private theorem box12133_9_gram1_checked : box12133_9_gram1.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram1_run box12133_9_gram1_left_eq box12133_9_gram1_right_eq box12133_9_gram2_checked box12133_9_gram79_checked

def box12133_9_gram223 : Tree 12 := .split 0 0x0 4 8 (99932984032999) box12133_9_gram224 box12133_9_gram263
private theorem box12133_9_gram223_checked : box12133_9_gram223.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram222_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram223_run box12133_9_gram223_left_eq box12133_9_gram223_right_eq box12133_9_gram224_checked box12133_9_gram263_checked

def box12133_9_gram222 : Tree 12 := .split 2 0x91a451a4 1 8 (117528569079968) box12133_9_gram223 box12133_9_gram264
private theorem box12133_9_gram222_checked : box12133_9_gram222.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram222_run box12133_9_gram222_left_eq box12133_9_gram222_right_eq box12133_9_gram223_checked box12133_9_gram264_checked

def box12133_9_gram0 : Tree 12 := .split 15 0x6120213032102130321021303210213032102130321084b9a895b083b173 1 10 (115399824534877) box12133_9_gram1 box12133_9_gram222
private theorem box12133_9_gram0_checked : box12133_9_gram0.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_start = true :=
  Tree.checkToFrom_split_eq box12133_9_gram0_run box12133_9_gram0_left_eq box12133_9_gram0_right_eq box12133_9_gram1_checked box12133_9_gram222_checked

def box12133_9 : CoherenceTree 12 := .box box12133_9_gram0

theorem box12133_9_checked : box12133_9.withAngles row12133Pattern row12133Orientation.signs row12133Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12133Pattern) (s := row12133Orientation.signs) (cuts := row12133Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12133_9_gram0)
    box12133_9_start_eq box12133_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
