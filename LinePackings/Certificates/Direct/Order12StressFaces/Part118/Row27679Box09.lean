module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram71
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram158
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram167
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram178
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram194
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram207
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.box27679_9_gram218

/-! # Gram checks for row 27679 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27679_9_gram15 : Tree 12 := .split 0 0x0 1 7 (-61211255911231) box27679_9_gram16 box27679_9_gram35
private theorem box27679_9_gram15_checked : box27679_9_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram15_run box27679_9_gram15_left_eq box27679_9_gram15_right_eq box27679_9_gram16_checked box27679_9_gram35_checked

def box27679_9_gram1 : Tree 12 := .split 3 0x549364315431 1 7 (-99105104960547) box27679_9_gram2 box27679_9_gram15
private theorem box27679_9_gram1_checked : box27679_9_gram1.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram1_run box27679_9_gram1_left_eq box27679_9_gram1_right_eq box27679_9_gram2_checked box27679_9_gram15_checked

def box27679_9_gram80 : Tree 12 := .split 0 0x0 3 4 (156774339299916) box27679_9_gram81 box27679_9_gram92
private theorem box27679_9_gram80_checked : box27679_9_gram80.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram70_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram80_run box27679_9_gram80_left_eq box27679_9_gram80_right_eq box27679_9_gram81_checked box27679_9_gram92_checked

def box27679_9_gram70 : Tree 12 := .split 1 0xb384 1 7 (-118052029485206) box27679_9_gram71 box27679_9_gram80
private theorem box27679_9_gram70_checked : box27679_9_gram70.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram54_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram70_run box27679_9_gram70_left_eq box27679_9_gram70_right_eq box27679_9_gram71_checked box27679_9_gram80_checked

def box27679_9_gram54 : Tree 12 := .split 0 0x0 3 4 (146843745583501) box27679_9_gram55 box27679_9_gram70
private theorem box27679_9_gram54_checked : box27679_9_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram54_run box27679_9_gram54_left_eq box27679_9_gram54_right_eq box27679_9_gram55_checked box27679_9_gram70_checked

def box27679_9_gram52 : Tree 12 := .split 2 0x91434031 1 7 (-136998954009864) box27679_9_gram53 box27679_9_gram54
private theorem box27679_9_gram52_checked : box27679_9_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram52_run box27679_9_gram52_left_eq box27679_9_gram52_right_eq box27679_9_gram53_checked box27679_9_gram54_checked

def box27679_9_gram51 : Tree 12 := .split 1 0x8271 3 4 (166704933016332) box27679_9_gram52 box27679_9_gram103
private theorem box27679_9_gram51_checked : box27679_9_gram51.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram51_run box27679_9_gram51_left_eq box27679_9_gram51_right_eq box27679_9_gram52_checked box27679_9_gram103_checked

def box27679_9_gram118 : Tree 12 := .split 0 0x0 3 4 (136913151867086) box27679_9_gram119 box27679_9_gram124
private theorem box27679_9_gram118_checked : box27679_9_gram118.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram117_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram118_run box27679_9_gram118_left_eq box27679_9_gram118_right_eq box27679_9_gram119_checked box27679_9_gram124_checked

def box27679_9_gram137 : Tree 12 := .split 0 0x0 3 4 (136913151867086) box27679_9_gram138 box27679_9_gram145
private theorem box27679_9_gram137_checked : box27679_9_gram137.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram117_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram137_run box27679_9_gram137_left_eq box27679_9_gram137_right_eq box27679_9_gram138_checked box27679_9_gram145_checked

def box27679_9_gram117 : Tree 12 := .split 1 0x5431 1 7 (-80158180435889) box27679_9_gram118 box27679_9_gram137
private theorem box27679_9_gram117_checked : box27679_9_gram117.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram116_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram117_run box27679_9_gram117_left_eq box27679_9_gram117_right_eq box27679_9_gram118_checked box27679_9_gram137_checked

def box27679_9_gram157 : Tree 12 := .split 0 0x0 3 4 (156774339299916) box27679_9_gram158 box27679_9_gram167
private theorem box27679_9_gram157_checked : box27679_9_gram157.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram156_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram157_run box27679_9_gram157_left_eq box27679_9_gram157_right_eq box27679_9_gram158_checked box27679_9_gram167_checked

def box27679_9_gram156 : Tree 12 := .split 2 0xb1939143 1 7 (-80158180435889) box27679_9_gram157 box27679_9_gram178
private theorem box27679_9_gram156_checked : box27679_9_gram156.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram116_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram156_run box27679_9_gram156_left_eq box27679_9_gram156_right_eq box27679_9_gram157_checked box27679_9_gram178_checked

def box27679_9_gram116 : Tree 12 := .split 0 0x0 3 4 (146843745583501) box27679_9_gram117 box27679_9_gram156
private theorem box27679_9_gram116_checked : box27679_9_gram116.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram115_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram116_run box27679_9_gram116_left_eq box27679_9_gram116_right_eq box27679_9_gram117_checked box27679_9_gram156_checked

def box27679_9_gram193 : Tree 12 := .split 0 0x0 3 4 (146843745583501) box27679_9_gram194 box27679_9_gram207
private theorem box27679_9_gram193_checked : box27679_9_gram193.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram115_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram193_run box27679_9_gram193_left_eq box27679_9_gram193_right_eq box27679_9_gram194_checked box27679_9_gram207_checked

def box27679_9_gram115 : Tree 12 := .split 3 0xb08380434031 1 7 (-61211255911231) box27679_9_gram116 box27679_9_gram193
private theorem box27679_9_gram115_checked : box27679_9_gram115.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram114_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram115_run box27679_9_gram115_left_eq box27679_9_gram115_right_eq box27679_9_gram116_checked box27679_9_gram193_checked

def box27679_9_gram114 : Tree 12 := .split 0 0x0 3 4 (166704933016332) box27679_9_gram115 box27679_9_gram218
private theorem box27679_9_gram114_checked : box27679_9_gram114.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram114_run box27679_9_gram114_left_eq box27679_9_gram114_right_eq box27679_9_gram115_checked box27679_9_gram218_checked

def box27679_9_gram50 : Tree 12 := .split 1 0xb384 1 7 (-99105104960547) box27679_9_gram51 box27679_9_gram114
private theorem box27679_9_gram50_checked : box27679_9_gram50.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram50_run box27679_9_gram50_left_eq box27679_9_gram50_right_eq box27679_9_gram51_checked box27679_9_gram114_checked

def box27679_9_gram0 : Tree 12 := .split 10 0x321021303210b184756371639753853121303210 3 4 (126982558150671) box27679_9_gram1 box27679_9_gram50
private theorem box27679_9_gram0_checked : box27679_9_gram0.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_start = true :=
  Tree.checkToFrom_split_eq box27679_9_gram0_run box27679_9_gram0_left_eq box27679_9_gram0_right_eq box27679_9_gram1_checked box27679_9_gram50_checked

def box27679_9 : CoherenceTree 12 := .box box27679_9_gram0

theorem box27679_9_checked : box27679_9.withAngles row27679Pattern row27679Orientation.signs row27679Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27679Pattern) (s := row27679Orientation.signs) (cuts := row27679Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27679_9_gram0)
    box27679_9_start_eq box27679_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
