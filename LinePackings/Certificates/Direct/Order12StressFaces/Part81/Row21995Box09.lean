module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram28
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram115
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram126
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram136
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram147
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram160
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram163
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram180
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram209
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.box21995_9_gram220

/-! # Gram checks for row 21995 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_9_gram31 : Tree 12 := .split 4 0x7032325021505310 1 11 (80539250930688) box21995_9_gram32 box21995_9_gram41
private theorem box21995_9_gram31_checked : box21995_9_gram31.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram31_run box21995_9_gram31_left_eq box21995_9_gram31_right_eq box21995_9_gram32_checked box21995_9_gram41_checked

def box21995_9_gram30 : Tree 12 := .split 0 0x0 0 5 (185989286465910) box21995_9_gram31 box21995_9_gram52
private theorem box21995_9_gram30_checked : box21995_9_gram30.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram30_run box21995_9_gram30_left_eq box21995_9_gram30_right_eq box21995_9_gram31_checked box21995_9_gram52_checked

def box21995_9_gram80 : Tree 12 := .split 0 0x0 1 11 (103427988558198) box21995_9_gram81 box21995_9_gram96
private theorem box21995_9_gram80_checked : box21995_9_gram80.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram79_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram80_run box21995_9_gram80_left_eq box21995_9_gram80_right_eq box21995_9_gram81_checked box21995_9_gram96_checked

def box21995_9_gram114 : Tree 12 := .split 0 0x0 0 5 (196735764336875) box21995_9_gram115 box21995_9_gram126
private theorem box21995_9_gram114_checked : box21995_9_gram114.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram113_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram114_run box21995_9_gram114_left_eq box21995_9_gram114_right_eq box21995_9_gram115_checked box21995_9_gram126_checked

def box21995_9_gram135 : Tree 12 := .split 1 0x98b1 0 5 (196735764336875) box21995_9_gram136 box21995_9_gram147
private theorem box21995_9_gram135_checked : box21995_9_gram135.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram113_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram135_run box21995_9_gram135_left_eq box21995_9_gram135_right_eq box21995_9_gram136_checked box21995_9_gram147_checked

def box21995_9_gram113 : Tree 12 := .split 0 0x0 1 11 (103427988558198) box21995_9_gram114 box21995_9_gram135
private theorem box21995_9_gram113_checked : box21995_9_gram113.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram79_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram113_run box21995_9_gram113_left_eq box21995_9_gram113_right_eq box21995_9_gram114_checked box21995_9_gram135_checked

def box21995_9_gram79 : Tree 12 := .split 0 0x0 0 5 (185989286465910) box21995_9_gram80 box21995_9_gram113
private theorem box21995_9_gram79_checked : box21995_9_gram79.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram79_run box21995_9_gram79_left_eq box21995_9_gram79_right_eq box21995_9_gram80_checked box21995_9_gram113_checked

def box21995_9_gram29 : Tree 12 := .split 0 0x0 1 11 (91983619744443) box21995_9_gram30 box21995_9_gram79
private theorem box21995_9_gram29_checked : box21995_9_gram29.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram29_run box21995_9_gram29_left_eq box21995_9_gram29_right_eq box21995_9_gram30_checked box21995_9_gram79_checked

def box21995_9_gram27 : Tree 12 := .split 0 0x0 0 5 (164496330723980) box21995_9_gram28 box21995_9_gram29
private theorem box21995_9_gram27_checked : box21995_9_gram27.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram27_run box21995_9_gram27_left_eq box21995_9_gram27_right_eq box21995_9_gram28_checked box21995_9_gram29_checked

def box21995_9_gram1 : Tree 12 := .split 3 0x502121303210 1 11 (69094882116933) box21995_9_gram2 box21995_9_gram27
private theorem box21995_9_gram1_checked : box21995_9_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram1_run box21995_9_gram1_left_eq box21995_9_gram1_right_eq box21995_9_gram2_checked box21995_9_gram27_checked

def box21995_9_gram162 : Tree 12 := .split 0 0x0 0 5 (185989286465910) box21995_9_gram163 box21995_9_gram180
private theorem box21995_9_gram162_checked : box21995_9_gram162.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram161_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram162_run box21995_9_gram162_left_eq box21995_9_gram162_right_eq box21995_9_gram163_checked box21995_9_gram180_checked

def box21995_9_gram161 : Tree 12 := .split 0 0x0 1 11 (137761094999463) box21995_9_gram162 box21995_9_gram209
private theorem box21995_9_gram161_checked : box21995_9_gram161.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram159_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram161_run box21995_9_gram161_left_eq box21995_9_gram161_right_eq box21995_9_gram162_checked box21995_9_gram209_checked

def box21995_9_gram159 : Tree 12 := .split 0 0x0 0 5 (164496330723980) box21995_9_gram160 box21995_9_gram161
private theorem box21995_9_gram159_checked : box21995_9_gram159.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram158_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram159_run box21995_9_gram159_left_eq box21995_9_gram159_right_eq box21995_9_gram160_checked box21995_9_gram161_checked

def box21995_9_gram158 : Tree 12 := .split 3 0x502121303210 1 11 (160649832626973) box21995_9_gram159 box21995_9_gram220
private theorem box21995_9_gram158_checked : box21995_9_gram158.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram158_run box21995_9_gram158_left_eq box21995_9_gram158_right_eq box21995_9_gram159_checked box21995_9_gram220_checked

def box21995_9_gram0 : Tree 12 := .split 16 0x7185712021537032805150212130321021532130321073852153325121303210 1 11 (114872357371953) box21995_9_gram1 box21995_9_gram158
private theorem box21995_9_gram0_checked : box21995_9_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_start = true :=
  Tree.checkToFrom_split_eq box21995_9_gram0_run box21995_9_gram0_left_eq box21995_9_gram0_right_eq box21995_9_gram1_checked box21995_9_gram158_checked

def box21995_9 : CoherenceTree 12 := .box box21995_9_gram0

theorem box21995_9_checked : box21995_9.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21995_9_gram0)
    box21995_9_start_eq box21995_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
