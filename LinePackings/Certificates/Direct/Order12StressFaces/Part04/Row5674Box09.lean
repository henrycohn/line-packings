module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.box5674_9_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.box5674_9_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.box5674_9_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.box5674_9_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.box5674_9_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.box5674_9_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.box5674_9_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.box5674_9_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.box5674_9_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.box5674_9_gram140

/-! # Gram checks for row 5674 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_9_gram19 : Tree 12 := .split 0 0x0 1 9 (65390315839521) box5674_9_gram20 box5674_9_gram43
private theorem box5674_9_gram19_checked : box5674_9_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram19_run box5674_9_gram19_left_eq box5674_9_gram19_right_eq box5674_9_gram20_checked box5674_9_gram43_checked

def box5674_9_gram3 : Tree 12 := .split 0 0x0 7 9 (-161441033371360) box5674_9_gram4 box5674_9_gram19
private theorem box5674_9_gram3_checked : box5674_9_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram3_run box5674_9_gram3_left_eq box5674_9_gram3_right_eq box5674_9_gram4_checked box5674_9_gram19_checked

def box5674_9_gram2 : Tree 12 := .split 0 0x0 3 9 (-128630928968585) box5674_9_gram3 box5674_9_gram56
private theorem box5674_9_gram2_checked : box5674_9_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram2_run box5674_9_gram2_left_eq box5674_9_gram2_right_eq box5674_9_gram3_checked box5674_9_gram56_checked

def box5674_9_gram1 : Tree 12 := .split 21 0x603272305320321021303210916250626032326121303210326121303210326121303210326121303210 1 9 (107463224817129) box5674_9_gram2 box5674_9_gram67
private theorem box5674_9_gram1_checked : box5674_9_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram1_run box5674_9_gram1_left_eq box5674_9_gram1_right_eq box5674_9_gram2_checked box5674_9_gram67_checked

def box5674_9_gram75 : Tree 12 := .split 0 0x0 1 9 (65390315839521) box5674_9_gram76 box5674_9_gram99
private theorem box5674_9_gram75_checked : box5674_9_gram75.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram74_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram75_run box5674_9_gram75_left_eq box5674_9_gram75_right_eq box5674_9_gram76_checked box5674_9_gram99_checked

def box5674_9_gram74 : Tree 12 := .split 0 0x0 7 9 (-69358615698396) box5674_9_gram75 box5674_9_gram108
private theorem box5674_9_gram74_checked : box5674_9_gram74.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram73_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram74_run box5674_9_gram74_left_eq box5674_9_gram74_right_eq box5674_9_gram75_checked box5674_9_gram108_checked

def box5674_9_gram73 : Tree 12 := .split 0 0x0 3 9 (-128630928968585) box5674_9_gram74 box5674_9_gram119
private theorem box5674_9_gram73_checked : box5674_9_gram73.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram72_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram73_run box5674_9_gram73_left_eq box5674_9_gram73_right_eq box5674_9_gram74_checked box5674_9_gram119_checked

def box5674_9_gram72 : Tree 12 := .split 14 0x32107230213032106032326121303210326121303210326121303210 1 9 (107463224817129) box5674_9_gram73 box5674_9_gram140
private theorem box5674_9_gram72_checked : box5674_9_gram72.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram72_run box5674_9_gram72_left_eq box5674_9_gram72_right_eq box5674_9_gram73_checked box5674_9_gram140_checked

def box5674_9_gram0 : Tree 12 := .split 15 0x3261213032102130321032612130321021303210b1636592326121303210 7 9 (-115399824534878) box5674_9_gram1 box5674_9_gram72
private theorem box5674_9_gram0_checked : box5674_9_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_start = true :=
  Tree.checkToFrom_split_eq box5674_9_gram0_run box5674_9_gram0_left_eq box5674_9_gram0_right_eq box5674_9_gram1_checked box5674_9_gram72_checked

def box5674_9 : CoherenceTree 12 := .box box5674_9_gram0

theorem box5674_9_checked : box5674_9.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box5674_9_gram0)
    box5674_9_start_eq box5674_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
