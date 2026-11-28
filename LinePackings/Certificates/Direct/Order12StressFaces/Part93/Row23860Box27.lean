module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram126
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram145
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram153
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram160
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram168
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram176
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram183
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram188
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram191
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram199
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram208
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram215
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box27.box23860_27_gram222

/-! # Gram checks for row 23860 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_27_gram8 : Tree 12 := .split 8 0x42536052651061b5a5b461b054b1b051 0 5 (178298801971072) box23860_27_gram9 box23860_27_gram18
private theorem box23860_27_gram8_checked : box23860_27_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram8_run box23860_27_gram8_left_eq box23860_27_gram8_right_eq box23860_27_gram9_checked box23860_27_gram18_checked

def box23860_27_gram29 : Tree 12 := .split 5 0x6052654161b061b5b051 0 5 (178298801971072) box23860_27_gram30 box23860_27_gram39
private theorem box23860_27_gram29_checked : box23860_27_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram29_run box23860_27_gram29_left_eq box23860_27_gram29_right_eq box23860_27_gram30_checked box23860_27_gram39_checked

def box23860_27_gram7 : Tree 12 := .split 0 0x0 1 11 (82362800189858) box23860_27_gram8 box23860_27_gram29
private theorem box23860_27_gram7_checked : box23860_27_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram7_run box23860_27_gram7_left_eq box23860_27_gram7_right_eq box23860_27_gram8_checked box23860_27_gram29_checked

def box23860_27_gram55 : Tree 12 := .split 1 0xa5b4 0 5 (198739591214072) box23860_27_gram56 box23860_27_gram67
private theorem box23860_27_gram55_checked : box23860_27_gram55.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram54_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram55_run box23860_27_gram55_left_eq box23860_27_gram55_right_eq box23860_27_gram56_checked box23860_27_gram67_checked

def box23860_27_gram79 : Tree 12 := .split 5 0xa541a143435195305310 1 11 (87776071735023) box23860_27_gram80 box23860_27_gram87
private theorem box23860_27_gram79_checked : box23860_27_gram79.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram78_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram79_run box23860_27_gram79_left_eq box23860_27_gram79_right_eq box23860_27_gram80_checked box23860_27_gram87_checked

def box23860_27_gram94 : Tree 12 := .split 5 0xa541a143435195305310 1 11 (87776071735023) box23860_27_gram95 box23860_27_gram102
private theorem box23860_27_gram94_checked : box23860_27_gram94.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram78_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram94_run box23860_27_gram94_left_eq box23860_27_gram94_right_eq box23860_27_gram95_checked box23860_27_gram102_checked

def box23860_27_gram78 : Tree 12 := .split 0 0x0 0 5 (198739591214072) box23860_27_gram79 box23860_27_gram94
private theorem box23860_27_gram78_checked : box23860_27_gram78.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram54_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram78_run box23860_27_gram78_left_eq box23860_27_gram78_right_eq box23860_27_gram79_checked box23860_27_gram94_checked

def box23860_27_gram54 : Tree 12 := .split 0 0x0 1 11 (82362800189858) box23860_27_gram55 box23860_27_gram78
private theorem box23860_27_gram54_checked : box23860_27_gram54.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram54_run box23860_27_gram54_left_eq box23860_27_gram54_right_eq box23860_27_gram55_checked box23860_27_gram78_checked

def box23860_27_gram6 : Tree 12 := .split 3 0x4381845154b1 0 5 (188519196592572) box23860_27_gram7 box23860_27_gram54
private theorem box23860_27_gram6_checked : box23860_27_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram6_run box23860_27_gram6_left_eq box23860_27_gram6_right_eq box23860_27_gram7_checked box23860_27_gram54_checked

def box23860_27_gram111 : Tree 12 := .split 3 0x4310405154b1 0 5 (178298801971072) box23860_27_gram112 box23860_27_gram117
private theorem box23860_27_gram111_checked : box23860_27_gram111.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram110_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram111_run box23860_27_gram111_left_eq box23860_27_gram111_right_eq box23860_27_gram112_checked box23860_27_gram117_checked

def box23860_27_gram110 : Tree 12 := .split 4 0x651061b061b5b051 1 11 (104015886370520) box23860_27_gram111 box23860_27_gram126
private theorem box23860_27_gram110_checked : box23860_27_gram110.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram109_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram110_run box23860_27_gram110_left_eq box23860_27_gram110_right_eq box23860_27_gram111_checked box23860_27_gram126_checked

def box23860_27_gram137 : Tree 12 := .split 6 0xa541a1436052435165405310 1 11 (98602614825354) box23860_27_gram138 box23860_27_gram145
private theorem box23860_27_gram137_checked : box23860_27_gram137.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram136_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram137_run box23860_27_gram137_left_eq box23860_27_gram137_right_eq box23860_27_gram138_checked box23860_27_gram145_checked

def box23860_27_gram152 : Tree 12 := .split 5 0xa541a143435195305310 1 11 (98602614825354) box23860_27_gram153 box23860_27_gram160
private theorem box23860_27_gram152_checked : box23860_27_gram152.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram136_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram152_run box23860_27_gram152_left_eq box23860_27_gram152_right_eq box23860_27_gram153_checked box23860_27_gram160_checked

def box23860_27_gram136 : Tree 12 := .split 1 0x54b1 0 5 (198739591214072) box23860_27_gram137 box23860_27_gram152
private theorem box23860_27_gram136_checked : box23860_27_gram136.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram135_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram136_run box23860_27_gram136_left_eq box23860_27_gram136_right_eq box23860_27_gram137_checked box23860_27_gram152_checked

def box23860_27_gram175 : Tree 12 := .split 3 0x845343515310 1 11 (109429157915685) box23860_27_gram176 box23860_27_gram183
private theorem box23860_27_gram175_checked : box23860_27_gram175.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram167_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram175_run box23860_27_gram175_left_eq box23860_27_gram175_right_eq box23860_27_gram176_checked box23860_27_gram183_checked

def box23860_27_gram167 : Tree 12 := .split 2 0xa5b454b1 0 5 (198739591214072) box23860_27_gram168 box23860_27_gram175
private theorem box23860_27_gram167_checked : box23860_27_gram167.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram135_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram167_run box23860_27_gram167_left_eq box23860_27_gram167_right_eq box23860_27_gram168_checked box23860_27_gram175_checked

def box23860_27_gram135 : Tree 12 := .split 0 0x0 1 11 (104015886370520) box23860_27_gram136 box23860_27_gram167
private theorem box23860_27_gram135_checked : box23860_27_gram135.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram109_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram135_run box23860_27_gram135_left_eq box23860_27_gram135_right_eq box23860_27_gram136_checked box23860_27_gram167_checked

def box23860_27_gram109 : Tree 12 := .split 1 0x4381 0 5 (188519196592572) box23860_27_gram110 box23860_27_gram135
private theorem box23860_27_gram109_checked : box23860_27_gram109.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram109_run box23860_27_gram109_left_eq box23860_27_gram109_right_eq box23860_27_gram110_checked box23860_27_gram135_checked

def box23860_27_gram5 : Tree 12 := .split 0 0x0 1 11 (93189343280189) box23860_27_gram6 box23860_27_gram109
private theorem box23860_27_gram5_checked : box23860_27_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram5_run box23860_27_gram5_left_eq box23860_27_gram5_right_eq box23860_27_gram6_checked box23860_27_gram109_checked

def box23860_27_gram3 : Tree 12 := .split 0 0x0 0 5 (168078407349572) box23860_27_gram4 box23860_27_gram5
private theorem box23860_27_gram3_checked : box23860_27_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram3_run box23860_27_gram3_left_eq box23860_27_gram3_right_eq box23860_27_gram4_checked box23860_27_gram5_checked

def box23860_27_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (71536257099527) box23860_27_gram2 box23860_27_gram3
private theorem box23860_27_gram1_checked : box23860_27_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram1_run box23860_27_gram1_left_eq box23860_27_gram1_right_eq box23860_27_gram2_checked box23860_27_gram3_checked

def box23860_27_gram198 : Tree 12 := .split 1 0x7385 1 11 (125668972551182) box23860_27_gram199 box23860_27_gram208
private theorem box23860_27_gram198_checked : box23860_27_gram198.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram190_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram198_run box23860_27_gram198_left_eq box23860_27_gram198_right_eq box23860_27_gram199_checked box23860_27_gram208_checked

def box23860_27_gram190 : Tree 12 := .split 3 0x61b5654054b1 0 5 (188519196592572) box23860_27_gram191 box23860_27_gram198
private theorem box23860_27_gram190_checked : box23860_27_gram190.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram189_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram190_run box23860_27_gram190_left_eq box23860_27_gram190_right_eq box23860_27_gram191_checked box23860_27_gram198_checked

def box23860_27_gram189 : Tree 12 := .split 0 0x0 1 11 (136495515641513) box23860_27_gram190 box23860_27_gram215
private theorem box23860_27_gram189_checked : box23860_27_gram189.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram187_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram189_run box23860_27_gram189_left_eq box23860_27_gram189_right_eq box23860_27_gram190_checked box23860_27_gram215_checked

def box23860_27_gram187 : Tree 12 := .split 0 0x0 0 5 (168078407349572) box23860_27_gram188 box23860_27_gram189
private theorem box23860_27_gram187_checked : box23860_27_gram187.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram186_left = true :=
  Tree.checkToFrom_split_eq box23860_27_gram187_run box23860_27_gram187_left_eq box23860_27_gram187_right_eq box23860_27_gram188_checked box23860_27_gram189_checked

def box23860_27_gram186 : Tree 12 := .split 18 0x502121303210215321303210215321303210215321303210215321303210215321303210 1 11 (158148601822175) box23860_27_gram187 box23860_27_gram222
private theorem box23860_27_gram186_checked : box23860_27_gram186.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_27_gram186_run box23860_27_gram186_left_eq box23860_27_gram186_right_eq box23860_27_gram187_checked box23860_27_gram222_checked

def box23860_27_gram0 : Tree 12 := .split 1 0x2153 1 11 (114842429460851) box23860_27_gram1 box23860_27_gram186
private theorem box23860_27_gram0_checked : box23860_27_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_27_start = true :=
  Tree.checkToFrom_split_eq box23860_27_gram0_run box23860_27_gram0_left_eq box23860_27_gram0_right_eq box23860_27_gram1_checked box23860_27_gram186_checked

def box23860_27 : CoherenceTree 12 := .box box23860_27_gram0

theorem box23860_27_checked : box23860_27.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (208775267882106, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (208775267882106, 208959985835573)) (t := box23860_27_gram0)
    box23860_27_start_eq box23860_27_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
