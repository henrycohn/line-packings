module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram10
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram42
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram58
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram104
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram129
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram148
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram155
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram163
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram170
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram179
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram184
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram189
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram192
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram204
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram207
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram216
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram223
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram231
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram234
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram239
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box29.box23860_29_gram248

/-! # Gram checks for row 23860 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_29_gram9 : Tree 12 := .split 22 0xa072705275327321712032107385a243a3727532432121303210a243a3727032425121303210738521505310 1 11 (77466409635969) box23860_29_gram10 box23860_29_gram13
private theorem box23860_29_gram9_checked : box23860_29_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram8_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram9_run box23860_29_gram9_left_eq box23860_29_gram9_right_eq box23860_29_gram10_checked box23860_29_gram13_checked

def box23860_29_gram8 : Tree 12 := .split 11 0x2130605265403240431061b5a5b440514321425354b1 0 5 (178685132959994) box23860_29_gram9 box23860_29_gram18
private theorem box23860_29_gram8_checked : box23860_29_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram8_run box23860_29_gram8_left_eq box23860_29_gram8_right_eq box23860_29_gram9_checked box23860_29_gram18_checked

def box23860_29_gram30 : Tree 12 := .split 13 0xa3727052753221303210a5b47053213032107385703221505310 1 11 (88164028518665) box23860_29_gram31 box23860_29_gram36
private theorem box23860_29_gram30_checked : box23860_29_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram29_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram30_run box23860_29_gram30_left_eq box23860_29_gram30_right_eq box23860_29_gram31_checked box23860_29_gram36_checked

def box23860_29_gram41 : Tree 12 := .split 3 0xa5b432505310 1 11 (88164028518665) box23860_29_gram42 box23860_29_gram49
private theorem box23860_29_gram41_checked : box23860_29_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram29_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram41_run box23860_29_gram41_left_eq box23860_29_gram41_right_eq box23860_29_gram42_checked box23860_29_gram49_checked

def box23860_29_gram29 : Tree 12 := .split 6 0x6052654164b061b061b5b051 0 5 (178685132959994) box23860_29_gram30 box23860_29_gram41
private theorem box23860_29_gram29_checked : box23860_29_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram29_run box23860_29_gram29_left_eq box23860_29_gram29_right_eq box23860_29_gram30_checked box23860_29_gram41_checked

def box23860_29_gram7 : Tree 12 := .split 1 0x4251 1 11 (82815219077317) box23860_29_gram8 box23860_29_gram29
private theorem box23860_29_gram7_checked : box23860_29_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram7_run box23860_29_gram7_left_eq box23860_29_gram7_right_eq box23860_29_gram8_checked box23860_29_gram29_checked

def box23860_29_gram57 : Tree 12 := .split 1 0xa5b4 0 5 (199114658815002) box23860_29_gram58 box23860_29_gram69
private theorem box23860_29_gram57_checked : box23860_29_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram56_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram57_run box23860_29_gram57_left_eq box23860_29_gram57_right_eq box23860_29_gram58_checked box23860_29_gram69_checked

def box23860_29_gram81 : Tree 12 := .split 2 0x95305310 1 11 (88164028518665) box23860_29_gram82 box23860_29_gram89
private theorem box23860_29_gram81_checked : box23860_29_gram81.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram80_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram81_run box23860_29_gram81_left_eq box23860_29_gram81_right_eq box23860_29_gram82_checked box23860_29_gram89_checked

def box23860_29_gram96 : Tree 12 := .split 2 0x95305310 1 11 (88164028518665) box23860_29_gram97 box23860_29_gram104
private theorem box23860_29_gram96_checked : box23860_29_gram96.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram80_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram96_run box23860_29_gram96_left_eq box23860_29_gram96_right_eq box23860_29_gram97_checked box23860_29_gram104_checked

def box23860_29_gram80 : Tree 12 := .split 1 0xa5b4 0 5 (199114658815002) box23860_29_gram81 box23860_29_gram96
private theorem box23860_29_gram80_checked : box23860_29_gram80.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram56_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram80_run box23860_29_gram80_left_eq box23860_29_gram80_right_eq box23860_29_gram81_checked box23860_29_gram96_checked

def box23860_29_gram56 : Tree 12 := .split 1 0x61b5 1 11 (82815219077317) box23860_29_gram57 box23860_29_gram80
private theorem box23860_29_gram56_checked : box23860_29_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram56_run box23860_29_gram56_left_eq box23860_29_gram56_right_eq box23860_29_gram57_checked box23860_29_gram80_checked

def box23860_29_gram6 : Tree 12 := .split 3 0x4381845154b1 0 5 (188899895887498) box23860_29_gram7 box23860_29_gram56
private theorem box23860_29_gram6_checked : box23860_29_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram6_run box23860_29_gram6_left_eq box23860_29_gram6_right_eq box23860_29_gram7_checked box23860_29_gram56_checked

def box23860_29_gram121 : Tree 12 := .split 2 0xa5b45310 1 11 (98861647401361) box23860_29_gram122 box23860_29_gram129
private theorem box23860_29_gram121_checked : box23860_29_gram121.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram113_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram121_run box23860_29_gram121_left_eq box23860_29_gram121_right_eq box23860_29_gram122_checked box23860_29_gram129_checked

def box23860_29_gram113 : Tree 12 := .split 3 0x4310405154b1 0 5 (178685132959994) box23860_29_gram114 box23860_29_gram121
private theorem box23860_29_gram113_checked : box23860_29_gram113.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram112_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram113_run box23860_29_gram113_left_eq box23860_29_gram113_right_eq box23860_29_gram114_checked box23860_29_gram121_checked

def box23860_29_gram134 : Tree 12 := .split 4 0xa5b4ba6461b554b1 0 5 (178685132959994) box23860_29_gram135 box23860_29_gram138
private theorem box23860_29_gram134_checked : box23860_29_gram134.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram112_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram134_run box23860_29_gram134_left_eq box23860_29_gram134_right_eq box23860_29_gram135_checked box23860_29_gram138_checked

def box23860_29_gram112 : Tree 12 := .split 5 0x651061b061b5b0518051 1 11 (104210456842709) box23860_29_gram113 box23860_29_gram134
private theorem box23860_29_gram112_checked : box23860_29_gram112.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram111_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram112_run box23860_29_gram112_left_eq box23860_29_gram112_right_eq box23860_29_gram113_checked box23860_29_gram134_checked

def box23860_29_gram147 : Tree 12 := .split 6 0xa541a1436052435165405310 1 11 (98861647401361) box23860_29_gram148 box23860_29_gram155
private theorem box23860_29_gram147_checked : box23860_29_gram147.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram146_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram147_run box23860_29_gram147_left_eq box23860_29_gram147_right_eq box23860_29_gram148_checked box23860_29_gram155_checked

def box23860_29_gram162 : Tree 12 := .split 5 0xa541a143435195305310 1 11 (98861647401361) box23860_29_gram163 box23860_29_gram170
private theorem box23860_29_gram162_checked : box23860_29_gram162.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram146_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram162_run box23860_29_gram162_left_eq box23860_29_gram162_right_eq box23860_29_gram163_checked box23860_29_gram170_checked

def box23860_29_gram146 : Tree 12 := .split 2 0x405154b1 0 5 (199114658815002) box23860_29_gram147 box23860_29_gram162
private theorem box23860_29_gram146_checked : box23860_29_gram146.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram145_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram146_run box23860_29_gram146_left_eq box23860_29_gram146_right_eq box23860_29_gram147_checked box23860_29_gram162_checked

def box23860_29_gram178 : Tree 12 := .split 20 0xa372a243a372a243a3727385a243a372753273854253a243a3727532321073854253435121505310 1 11 (109559266284057) box23860_29_gram179 box23860_29_gram184
private theorem box23860_29_gram178_checked : box23860_29_gram178.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram177_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram178_run box23860_29_gram178_left_eq box23860_29_gram178_right_eq box23860_29_gram179_checked box23860_29_gram184_checked

def box23860_29_gram188 : Tree 12 := .split 14 0xa37270323240425395434051954194b091b0b96061b5738554b1b051 0 5 (204222040278754) box23860_29_gram189 box23860_29_gram192
private theorem box23860_29_gram188_checked : box23860_29_gram188.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram187_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram188_run box23860_29_gram188_left_eq box23860_29_gram188_right_eq box23860_29_gram189_checked box23860_29_gram192_checked

def box23860_29_gram187 : Tree 12 := .split 3 0x845343515310 1 11 (109559266284057) box23860_29_gram188 box23860_29_gram195
private theorem box23860_29_gram187_checked : box23860_29_gram187.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram177_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram187_run box23860_29_gram187_left_eq box23860_29_gram187_right_eq box23860_29_gram188_checked box23860_29_gram195_checked

def box23860_29_gram177 : Tree 12 := .split 2 0xa5b454b1 0 5 (199114658815002) box23860_29_gram178 box23860_29_gram187
private theorem box23860_29_gram177_checked : box23860_29_gram177.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram145_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram177_run box23860_29_gram177_left_eq box23860_29_gram177_right_eq box23860_29_gram178_checked box23860_29_gram187_checked

def box23860_29_gram145 : Tree 12 := .split 0 0x0 1 11 (104210456842709) box23860_29_gram146 box23860_29_gram177
private theorem box23860_29_gram145_checked : box23860_29_gram145.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram111_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram145_run box23860_29_gram145_left_eq box23860_29_gram145_right_eq box23860_29_gram146_checked box23860_29_gram177_checked

def box23860_29_gram111 : Tree 12 := .split 1 0x4381 0 5 (188899895887498) box23860_29_gram112 box23860_29_gram145
private theorem box23860_29_gram111_checked : box23860_29_gram111.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram111_run box23860_29_gram111_left_eq box23860_29_gram111_right_eq box23860_29_gram112_checked box23860_29_gram145_checked

def box23860_29_gram5 : Tree 12 := .split 0 0x0 1 11 (93512837960013) box23860_29_gram6 box23860_29_gram111
private theorem box23860_29_gram5_checked : box23860_29_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram5_run box23860_29_gram5_left_eq box23860_29_gram5_right_eq box23860_29_gram6_checked box23860_29_gram111_checked

def box23860_29_gram3 : Tree 12 := .split 0 0x0 0 5 (168470370032490) box23860_29_gram4 box23860_29_gram5
private theorem box23860_29_gram3_checked : box23860_29_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram3_run box23860_29_gram3_left_eq box23860_29_gram3_right_eq box23860_29_gram4_checked box23860_29_gram5_checked

def box23860_29_gram1 : Tree 12 := .split 18 0x502121303210215321303210215321303210215321303210215321303210215321303210 1 11 (72117600194622) box23860_29_gram2 box23860_29_gram3
private theorem box23860_29_gram1_checked : box23860_29_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram1_run box23860_29_gram1_left_eq box23860_29_gram1_right_eq box23860_29_gram2_checked box23860_29_gram3_checked

def box23860_29_gram215 : Tree 12 := .split 2 0xa5b454b1 0 5 (199114658815002) box23860_29_gram216 box23860_29_gram223
private theorem box23860_29_gram215_checked : box23860_29_gram215.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram214_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram215_run box23860_29_gram215_left_eq box23860_29_gram215_right_eq box23860_29_gram216_checked box23860_29_gram223_checked

def box23860_29_gram230 : Tree 12 := .split 2 0x61b554b1 0 5 (199114658815002) box23860_29_gram231 box23860_29_gram234
private theorem box23860_29_gram230_checked : box23860_29_gram230.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram214_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram230_run box23860_29_gram230_left_eq box23860_29_gram230_right_eq box23860_29_gram231_checked box23860_29_gram234_checked

def box23860_29_gram214 : Tree 12 := .split 2 0x73855310 1 11 (125605694608100) box23860_29_gram215 box23860_29_gram230
private theorem box23860_29_gram214_checked : box23860_29_gram214.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram206_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram214_run box23860_29_gram214_left_eq box23860_29_gram214_right_eq box23860_29_gram215_checked box23860_29_gram230_checked

def box23860_29_gram206 : Tree 12 := .split 3 0x61b5654054b1 0 5 (188899895887498) box23860_29_gram207 box23860_29_gram214
private theorem box23860_29_gram206_checked : box23860_29_gram206.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram205_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram206_run box23860_29_gram206_left_eq box23860_29_gram206_right_eq box23860_29_gram207_checked box23860_29_gram214_checked

def box23860_29_gram205 : Tree 12 := .split 1 0x5310 1 11 (136303313490796) box23860_29_gram206 box23860_29_gram239
private theorem box23860_29_gram205_checked : box23860_29_gram205.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram203_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram205_run box23860_29_gram205_left_eq box23860_29_gram205_right_eq box23860_29_gram206_checked box23860_29_gram239_checked

def box23860_29_gram203 : Tree 12 := .split 0 0x0 0 5 (168470370032490) box23860_29_gram204 box23860_29_gram205
private theorem box23860_29_gram203_checked : box23860_29_gram203.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram202_left = true :=
  Tree.checkToFrom_split_eq box23860_29_gram203_run box23860_29_gram203_left_eq box23860_29_gram203_right_eq box23860_29_gram204_checked box23860_29_gram205_checked

def box23860_29_gram202 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (157698551256187) box23860_29_gram203 box23860_29_gram248
private theorem box23860_29_gram202_checked : box23860_29_gram202.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_29_gram202_run box23860_29_gram202_left_eq box23860_29_gram202_right_eq box23860_29_gram203_checked box23860_29_gram248_checked

def box23860_29_gram0 : Tree 12 := .split 4 0x2153213032102153 1 11 (114908075725405) box23860_29_gram1 box23860_29_gram202
private theorem box23860_29_gram0_checked : box23860_29_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_29_start = true :=
  Tree.checkToFrom_split_eq box23860_29_gram0_run box23860_29_gram0_left_eq box23860_29_gram0_right_eq box23860_29_gram1_checked box23860_29_gram202_checked

def box23860_29 : CoherenceTree 12 := .box box23860_29_gram0

theorem box23860_29_checked : box23860_29.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (209144703789039, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (209144703789039, 209329421742506)) (t := box23860_29_gram0)
    box23860_29_start_eq box23860_29_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
