module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram808_right.bind (run row27686Orientation.signs 15 0x63206052504164a55273985395435471537140313270914375a143717031))).map Grid.toRows)
private def box27686_31_gram824_run0 : Option (Grid 12) := box27686_31_gram824_run0Rows.map Grid.ofRows
private theorem box27686_31_gram824_run0_eq : (box27686_31_gram808_right.bind (run row27686Orientation.signs 15 0x63206052504164a55273985395435471537140313270914375a143717031)) = box27686_31_gram824_run0 := by decide +kernel

private theorem box27686_31_gram824_run : box27686_31_gram808_right.bind (run row27686Orientation.signs 15 0x63206052504164a55273985395435471537140313270914375a143717031) = box27686_31_gram824_run0 :=
  box27686_31_gram824_run0_eq

private def box27686_31_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram824_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram824_left : Option (Grid 12) := box27686_31_gram824_leftRows.map Grid.ofRows
private theorem box27686_31_gram824_left_eq : splitChild? row27686Orientation.signs box27686_31_gram824_run0 0 0 1 10 (130764448847996) false = box27686_31_gram824_left := by decide +kernel

private def box27686_31_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram824_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram824_right : Option (Grid 12) := box27686_31_gram824_rightRows.map Grid.ofRows
private theorem box27686_31_gram824_right_eq : splitChild? row27686Orientation.signs box27686_31_gram824_run0 0 0 1 10 (130764448847996) true = box27686_31_gram824_right := by decide +kernel

private def box27686_31_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram824_left.bind (run row27686Orientation.signs 3 0x849387a175a1))).map Grid.toRows)
private def box27686_31_gram825_run0 : Option (Grid 12) := box27686_31_gram825_run0Rows.map Grid.ofRows
private theorem box27686_31_gram825_run0_eq : (box27686_31_gram824_left.bind (run row27686Orientation.signs 3 0x849387a175a1)) = box27686_31_gram825_run0 := by decide +kernel

private theorem box27686_31_gram825_run : box27686_31_gram824_left.bind (run row27686Orientation.signs 3 0x849387a175a1) = box27686_31_gram825_run0 :=
  box27686_31_gram825_run0_eq

private def box27686_31_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram825_run0 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram825_left : Option (Grid 12) := box27686_31_gram825_leftRows.map Grid.ofRows
private theorem box27686_31_gram825_left_eq : splitChild? row27686Orientation.signs box27686_31_gram825_run0 0 0 3 7 (-18770738986534) false = box27686_31_gram825_left := by decide +kernel

private def box27686_31_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram825_run0 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram825_right : Option (Grid 12) := box27686_31_gram825_rightRows.map Grid.ofRows
private theorem box27686_31_gram825_right_eq : splitChild? row27686Orientation.signs box27686_31_gram825_run0 0 0 3 7 (-18770738986534) true = box27686_31_gram825_right := by decide +kernel

private def box27686_31_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram825_left.bind (run row27686Orientation.signs 32 0x61a52173a653635260522130321052732173213032102173213032102173984021303210217380735073847140312130321087a375a321739143a37153714371))).map Grid.toRows)
private def box27686_31_gram826_run0 : Option (Grid 12) := box27686_31_gram826_run0Rows.map Grid.ofRows
private theorem box27686_31_gram826_run0_eq : (box27686_31_gram825_left.bind (run row27686Orientation.signs 32 0x61a52173a653635260522130321052732173213032102173213032102173984021303210217380735073847140312130321087a375a321739143a37153714371)) = box27686_31_gram826_run0 := by decide +kernel

private theorem box27686_31_gram826_run : box27686_31_gram825_left.bind (run row27686Orientation.signs 32 0x61a52173a653635260522130321052732173213032102173213032102173984021303210217380735073847140312130321087a375a321739143a37153714371) = box27686_31_gram826_run0 :=
  box27686_31_gram826_run0_eq

private def box27686_31_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram826_run0 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram826_left : Option (Grid 12) := box27686_31_gram826_leftRows.map Grid.ofRows
private theorem box27686_31_gram826_left_eq : splitChild? row27686Orientation.signs box27686_31_gram826_run0 0 0 1 7 (-80846566055899) false = box27686_31_gram826_left := by decide +kernel

private def box27686_31_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram826_run0 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram826_right : Option (Grid 12) := box27686_31_gram826_rightRows.map Grid.ofRows
private theorem box27686_31_gram826_right_eq : splitChild? row27686Orientation.signs box27686_31_gram826_run0 0 0 1 7 (-80846566055899) true = box27686_31_gram826_right := by decide +kernel

private def box27686_31_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram826_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a675987396528621a9409740954086b961a596a392a390a3a9839873a27382735273817321735073a65395436352763282a1547163715371973140313270a94098409140a67587a375a38493a2735273a07380736352763275a1a4718471a3715371437170319610))).map Grid.toRows)
private def box27686_31_gram827_run0 : Option (Grid 12) := box27686_31_gram827_run0Rows.map Grid.ofRows
private theorem box27686_31_gram827_run0_eq : (box27686_31_gram826_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a675987396528621a9409740954086b961a596a392a390a3a9839873a27382735273817321735073a65395436352763282a1547163715371973140313270a94098409140a67587a375a38493a2735273a07380736352763275a1a4718471a3715371437170319610)) = box27686_31_gram827_run0 := by decide +kernel

private def box27686_31_gram827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram827_run0.bind (run row27686Orientation.signs 23 0x63a996b898b6a675987396528621a9409740954086b961a596a392a390a3a9839873a27382735273817321735073))).map Grid.toRows)
private def box27686_31_gram827_run32 : Option (Grid 12) := box27686_31_gram827_run32Rows.map Grid.ofRows
private theorem box27686_31_gram827_run32_eq : (box27686_31_gram827_run0.bind (run row27686Orientation.signs 23 0x63a996b898b6a675987396528621a9409740954086b961a596a392a390a3a9839873a27382735273817321735073)) = box27686_31_gram827_run32 := by decide +kernel

private theorem box27686_31_gram827_run : box27686_31_gram826_left.bind (run row27686Orientation.signs 55 0x63a996b898b6a675987396528621a9409740954086b961a596a392a390a3a9839873a27382735273817321735073a65395436352763282a1547163715371973140313270a94098409140a67587a375a38493a2735273a07380736352763275a1a4718471a3715371437170319610) = box27686_31_gram827_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63a996b898b6a675987396528621a9409740954086b961a596a392a390a3a9839873a27382735273817321735073a65395436352763282a1547163715371973140313270a94098409140a67587a375a38493a2735273a07380736352763275a1a4718471a3715371437170319610 box27686_31_gram827_run0_eq (box27686_31_gram827_run32_eq)

def box27686_31_gram827 : Tree 12 := .close 55 0x63a996b898b6a675987396528621a9409740954086b961a596a392a390a3a9839873a27382735273817321735073a65395436352763282a1547163715371973140313270a94098409140a67587a375a38493a2735273a07380736352763275a1a4718471a3715371437170319610
private theorem box27686_31_gram827_checked : box27686_31_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram826_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram827_run (by decide +kernel)

private def box27686_31_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram826_right.bind (run row27686Orientation.signs 32 0x6054649354936492956296526452635260526450321096b842a798b6529692a3a273527321739652427150318621a940321086b961a5957496a392a390a39873a27382735273817321735073a65395436352547163715371974197314031a940984096103210a67587a375a3849352732173a073807391439043763287a175a1a4718471a37153714371703121303210))).map Grid.toRows)
private def box27686_31_gram828_run0 : Option (Grid 12) := box27686_31_gram828_run0Rows.map Grid.ofRows
private theorem box27686_31_gram828_run0_eq : (box27686_31_gram826_right.bind (run row27686Orientation.signs 32 0x6054649354936492956296526452635260526450321096b842a798b6529692a3a273527321739652427150318621a940321086b961a5957496a392a390a39873a27382735273817321735073a65395436352547163715371974197314031a940984096103210a67587a375a3849352732173a073807391439043763287a175a1a4718471a37153714371703121303210)) = box27686_31_gram828_run0 := by decide +kernel

private def box27686_31_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram828_run0.bind (run row27686Orientation.signs 32 0x6054649354936492956296526452635260526450321096b842a798b6529692a3a273527321739652427150318621a940321086b961a5957496a392a390a39873a27382735273817321735073a6539543))).map Grid.toRows)
private def box27686_31_gram828_run32 : Option (Grid 12) := box27686_31_gram828_run32Rows.map Grid.ofRows
private theorem box27686_31_gram828_run32_eq : (box27686_31_gram828_run0.bind (run row27686Orientation.signs 32 0x6054649354936492956296526452635260526450321096b842a798b6529692a3a273527321739652427150318621a940321086b961a5957496a392a390a39873a27382735273817321735073a6539543)) = box27686_31_gram828_run32 := by decide +kernel

private def box27686_31_gram828_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram828_run32.bind (run row27686Orientation.signs 8 0x60546493549364929562965264526352))).map Grid.toRows)
private def box27686_31_gram828_run64 : Option (Grid 12) := box27686_31_gram828_run64Rows.map Grid.ofRows
private theorem box27686_31_gram828_run64_eq : (box27686_31_gram828_run32.bind (run row27686Orientation.signs 8 0x60546493549364929562965264526352)) = box27686_31_gram828_run64 := by decide +kernel

private theorem box27686_31_gram828_run : box27686_31_gram826_right.bind (run row27686Orientation.signs 72 0x6054649354936492956296526452635260526450321096b842a798b6529692a3a273527321739652427150318621a940321086b961a5957496a392a390a39873a27382735273817321735073a65395436352547163715371974197314031a940984096103210a67587a375a3849352732173a073807391439043763287a175a1a4718471a37153714371703121303210) = box27686_31_gram828_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x6054649354936492956296526452635260526450321096b842a798b6529692a3a273527321739652427150318621a940321086b961a5957496a392a390a39873a27382735273817321735073a65395436352547163715371974197314031a940984096103210a67587a375a3849352732173a073807391439043763287a175a1a4718471a37153714371703121303210 box27686_31_gram828_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x6054649354936492956296526452635260526450321096b842a798b6529692a3a273527321739652427150318621a940321086b961a5957496a392a390a39873a27382735273817321735073a6539543 box27686_31_gram828_run32_eq (box27686_31_gram828_run64_eq))

def box27686_31_gram828 : Tree 12 := .close 72 0x6054649354936492956296526452635260526450321096b842a798b6529692a3a273527321739652427150318621a940321086b961a5957496a392a390a39873a27382735273817321735073a65395436352547163715371974197314031a940984096103210a67587a375a3849352732173a073807391439043763287a175a1a4718471a37153714371703121303210
private theorem box27686_31_gram828_checked : box27686_31_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram826_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram828_run (by decide +kernel)

def box27686_31_gram826 : Tree 12 := .split 32 0x61a52173a653635260522130321052732173213032102173213032102173984021303210217380735073847140312130321087a375a321739143a37153714371 1 7 (-80846566055899) box27686_31_gram827 box27686_31_gram828
private theorem box27686_31_gram826_checked : box27686_31_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram825_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram826_run box27686_31_gram826_left_eq box27686_31_gram826_right_eq box27686_31_gram827_checked box27686_31_gram828_checked

private def box27686_31_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram825_right.bind (run row27686Orientation.signs 22 0x61a563525273a65376536352984091403210527321733210847153712130321087a375a321738073a3716371))).map Grid.toRows)
private def box27686_31_gram829_run0 : Option (Grid 12) := box27686_31_gram829_run0Rows.map Grid.ofRows
private theorem box27686_31_gram829_run0_eq : (box27686_31_gram825_right.bind (run row27686Orientation.signs 22 0x61a563525273a65376536352984091403210527321733210847153712130321087a375a321738073a3716371)) = box27686_31_gram829_run0 := by decide +kernel

private theorem box27686_31_gram829_run : box27686_31_gram825_right.bind (run row27686Orientation.signs 22 0x61a563525273a65376536352984091403210527321733210847153712130321087a375a321738073a3716371) = box27686_31_gram829_run0 :=
  box27686_31_gram829_run0_eq

private def box27686_31_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram829_run0 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram829_left : Option (Grid 12) := box27686_31_gram829_leftRows.map Grid.ofRows
private theorem box27686_31_gram829_left_eq : splitChild? row27686Orientation.signs box27686_31_gram829_run0 0 0 1 7 (-80846566055899) false = box27686_31_gram829_left := by decide +kernel

private def box27686_31_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram829_run0 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram829_right : Option (Grid 12) := box27686_31_gram829_rightRows.map Grid.ofRows
private theorem box27686_31_gram829_right_eq : splitChild? row27686Orientation.signs box27686_31_gram829_run0 0 0 1 7 (-80846566055899) true = box27686_31_gram829_right := by decide +kernel

private def box27686_31_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram829_left.bind (run row27686Orientation.signs 32 0x98b69683987363528621974086b961a596a382a390a3a9839873a2738273527381732173a65363526371537140313270a9409840a67587a375a380a384935273a073763275a19671a471a3715371437197317031))).map Grid.toRows)
private def box27686_31_gram830_run0 : Option (Grid 12) := box27686_31_gram830_run0Rows.map Grid.ofRows
private theorem box27686_31_gram830_run0_eq : (box27686_31_gram829_left.bind (run row27686Orientation.signs 32 0x98b69683987363528621974086b961a596a382a390a3a9839873a2738273527381732173a65363526371537140313270a9409840a67587a375a380a384935273a073763275a19671a471a3715371437197317031)) = box27686_31_gram830_run0 := by decide +kernel

private def box27686_31_gram830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram830_run0.bind (run row27686Orientation.signs 10 0x98b69683987363528621974086b961a596a382a3))).map Grid.toRows)
private def box27686_31_gram830_run32 : Option (Grid 12) := box27686_31_gram830_run32Rows.map Grid.ofRows
private theorem box27686_31_gram830_run32_eq : (box27686_31_gram830_run0.bind (run row27686Orientation.signs 10 0x98b69683987363528621974086b961a596a382a3)) = box27686_31_gram830_run32 := by decide +kernel

private theorem box27686_31_gram830_run : box27686_31_gram829_left.bind (run row27686Orientation.signs 42 0x98b69683987363528621974086b961a596a382a390a3a9839873a2738273527381732173a65363526371537140313270a9409840a67587a375a380a384935273a073763275a19671a471a3715371437197317031) = box27686_31_gram830_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b69683987363528621974086b961a596a382a390a3a9839873a2738273527381732173a65363526371537140313270a9409840a67587a375a380a384935273a073763275a19671a471a3715371437197317031 box27686_31_gram830_run0_eq (box27686_31_gram830_run32_eq)

def box27686_31_gram830 : Tree 12 := .close 42 0x98b69683987363528621974086b961a596a382a390a3a9839873a2738273527381732173a65363526371537140313270a9409840a67587a375a380a384935273a073763275a19671a471a3715371437197317031
private theorem box27686_31_gram830_checked : box27686_31_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram829_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram830_run (by decide +kernel)

private def box27686_31_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram829_right.bind (run row27686Orientation.signs 32 0x63a996b898b696526352a6218621a940321086b961a5957496a392a3a9839873a2738273527381732173a653954363525471637153719741973140313270a9409840961061a5a67587a375a380a384935273a0738073a653914390436072763275a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_31_gram831_run0 : Option (Grid 12) := box27686_31_gram831_run0Rows.map Grid.ofRows
private theorem box27686_31_gram831_run0_eq : (box27686_31_gram829_right.bind (run row27686Orientation.signs 32 0x63a996b898b696526352a6218621a940321086b961a5957496a392a3a9839873a2738273527381732173a653954363525471637153719741973140313270a9409840961061a5a67587a375a380a384935273a0738073a653914390436072763275a1a4718471a371537143717031)) = box27686_31_gram831_run0 := by decide +kernel

private def box27686_31_gram831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram831_run0.bind (run row27686Orientation.signs 23 0x63a996b898b696526352a6218621a940321086b961a5957496a392a3a9839873a2738273527381732173a6539543))).map Grid.toRows)
private def box27686_31_gram831_run32 : Option (Grid 12) := box27686_31_gram831_run32Rows.map Grid.ofRows
private theorem box27686_31_gram831_run32_eq : (box27686_31_gram831_run0.bind (run row27686Orientation.signs 23 0x63a996b898b696526352a6218621a940321086b961a5957496a392a3a9839873a2738273527381732173a6539543)) = box27686_31_gram831_run32 := by decide +kernel

private theorem box27686_31_gram831_run : box27686_31_gram829_right.bind (run row27686Orientation.signs 55 0x63a996b898b696526352a6218621a940321086b961a5957496a392a3a9839873a2738273527381732173a653954363525471637153719741973140313270a9409840961061a5a67587a375a380a384935273a0738073a653914390436072763275a1a4718471a371537143717031) = box27686_31_gram831_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63a996b898b696526352a6218621a940321086b961a5957496a392a3a9839873a2738273527381732173a653954363525471637153719741973140313270a9409840961061a5a67587a375a380a384935273a0738073a653914390436072763275a1a4718471a371537143717031 box27686_31_gram831_run0_eq (box27686_31_gram831_run32_eq)

def box27686_31_gram831 : Tree 12 := .close 55 0x63a996b898b696526352a6218621a940321086b961a5957496a392a3a9839873a2738273527381732173a653954363525471637153719741973140313270a9409840961061a5a67587a375a380a384935273a0738073a653914390436072763275a1a4718471a371537143717031
private theorem box27686_31_gram831_checked : box27686_31_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram829_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram831_run (by decide +kernel)

def box27686_31_gram829 : Tree 12 := .split 22 0x61a563525273a65376536352984091403210527321733210847153712130321087a375a321738073a3716371 1 7 (-80846566055899) box27686_31_gram830 box27686_31_gram831
private theorem box27686_31_gram829_checked : box27686_31_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram825_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram829_run box27686_31_gram829_left_eq box27686_31_gram829_right_eq box27686_31_gram830_checked box27686_31_gram831_checked

def box27686_31_gram825 : Tree 12 := .split 3 0x849387a175a1 3 7 (-18770738986534) box27686_31_gram826 box27686_31_gram829
private theorem box27686_31_gram825_checked : box27686_31_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram824_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram825_run box27686_31_gram825_left_eq box27686_31_gram825_right_eq box27686_31_gram826_checked box27686_31_gram829_checked

private def box27686_31_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram824_right.bind (run row27686Orientation.signs 8 0x6052527332102173507375a1a4712130))).map Grid.toRows)
private def box27686_31_gram832_run0 : Option (Grid 12) := box27686_31_gram832_run0Rows.map Grid.ofRows
private theorem box27686_31_gram832_run0_eq : (box27686_31_gram824_right.bind (run row27686Orientation.signs 8 0x6052527332102173507375a1a4712130)) = box27686_31_gram832_run0 := by decide +kernel

private theorem box27686_31_gram832_run : box27686_31_gram824_right.bind (run row27686Orientation.signs 8 0x6052527332102173507375a1a4712130) = box27686_31_gram832_run0 :=
  box27686_31_gram832_run0_eq

private def box27686_31_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram832_run0 0 0 3 7 (-18770738986534) false).map Grid.toRows)
private def box27686_31_gram832_left : Option (Grid 12) := box27686_31_gram832_leftRows.map Grid.ofRows
private theorem box27686_31_gram832_left_eq : splitChild? row27686Orientation.signs box27686_31_gram832_run0 0 0 3 7 (-18770738986534) false = box27686_31_gram832_left := by decide +kernel

private def box27686_31_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram832_run0 0 0 3 7 (-18770738986534) true).map Grid.toRows)
private def box27686_31_gram832_right : Option (Grid 12) := box27686_31_gram832_rightRows.map Grid.ofRows
private theorem box27686_31_gram832_right_eq : splitChild? row27686Orientation.signs box27686_31_gram832_run0 0 0 3 7 (-18770738986534) true = box27686_31_gram832_right := by decide +kernel

private def box27686_31_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram832_left.bind (run row27686Orientation.signs 32 0xa6757632635232a0a94090a3a2738273527332a0a94090a3a27332a0a9409840914090a38493a27332a0a940984090a3807384715371a0314031a940961061a587a375a38493a273a073a65391436352a371537143717031))).map Grid.toRows)
private def box27686_31_gram833_run0 : Option (Grid 12) := box27686_31_gram833_run0Rows.map Grid.ofRows
private theorem box27686_31_gram833_run0_eq : (box27686_31_gram832_left.bind (run row27686Orientation.signs 32 0xa6757632635232a0a94090a3a2738273527332a0a94090a3a27332a0a9409840914090a38493a27332a0a940984090a3807384715371a0314031a940961061a587a375a38493a273a073a65391436352a371537143717031)) = box27686_31_gram833_run0 := by decide +kernel

private def box27686_31_gram833_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram833_run0.bind (run row27686Orientation.signs 12 0xa6757632635232a0a94090a3a2738273527332a0a94090a3))).map Grid.toRows)
private def box27686_31_gram833_run32 : Option (Grid 12) := box27686_31_gram833_run32Rows.map Grid.ofRows
private theorem box27686_31_gram833_run32_eq : (box27686_31_gram833_run0.bind (run row27686Orientation.signs 12 0xa6757632635232a0a94090a3a2738273527332a0a94090a3)) = box27686_31_gram833_run32 := by decide +kernel

private theorem box27686_31_gram833_run : box27686_31_gram832_left.bind (run row27686Orientation.signs 44 0xa6757632635232a0a94090a3a2738273527332a0a94090a3a27332a0a9409840914090a38493a27332a0a940984090a3807384715371a0314031a940961061a587a375a38493a273a073a65391436352a371537143717031) = box27686_31_gram833_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xa6757632635232a0a94090a3a2738273527332a0a94090a3a27332a0a9409840914090a38493a27332a0a940984090a3807384715371a0314031a940961061a587a375a38493a273a073a65391436352a371537143717031 box27686_31_gram833_run0_eq (box27686_31_gram833_run32_eq)

private def box27686_31_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram833_run32 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram833_left : Option (Grid 12) := box27686_31_gram833_leftRows.map Grid.ofRows
private theorem box27686_31_gram833_left_eq : splitChild? row27686Orientation.signs box27686_31_gram833_run32 0 0 1 7 (-80846566055899) false = box27686_31_gram833_left := by decide +kernel

private def box27686_31_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram833_run32 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram833_right : Option (Grid 12) := box27686_31_gram833_rightRows.map Grid.ofRows
private theorem box27686_31_gram833_right_eq : splitChild? row27686Orientation.signs box27686_31_gram833_run32 0 0 1 7 (-80846566055899) true = box27686_31_gram833_right := by decide +kernel

private def box27686_31_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram833_left.bind (run row27686Orientation.signs 32 0x706276916091619097409140961060a996b898b661a590a3a69398739652635260524031862132a0a940974086b961a5a675957487a396a375a392a390a39873a273527381732173a0735073a65395439143635275a1a4715471a371637153714371974197317031))).map Grid.toRows)
private def box27686_31_gram834_run0 : Option (Grid 12) := box27686_31_gram834_run0Rows.map Grid.ofRows
private theorem box27686_31_gram834_run0_eq : (box27686_31_gram833_left.bind (run row27686Orientation.signs 32 0x706276916091619097409140961060a996b898b661a590a3a69398739652635260524031862132a0a940974086b961a5a675957487a396a375a392a390a39873a273527381732173a0735073a65395439143635275a1a4715471a371637153714371974197317031)) = box27686_31_gram834_run0 := by decide +kernel

private def box27686_31_gram834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram834_run0.bind (run row27686Orientation.signs 20 0x706276916091619097409140961060a996b898b661a590a3a69398739652635260524031862132a0))).map Grid.toRows)
private def box27686_31_gram834_run32 : Option (Grid 12) := box27686_31_gram834_run32Rows.map Grid.ofRows
private theorem box27686_31_gram834_run32_eq : (box27686_31_gram834_run0.bind (run row27686Orientation.signs 20 0x706276916091619097409140961060a996b898b661a590a3a69398739652635260524031862132a0)) = box27686_31_gram834_run32 := by decide +kernel

private theorem box27686_31_gram834_run : box27686_31_gram833_left.bind (run row27686Orientation.signs 52 0x706276916091619097409140961060a996b898b661a590a3a69398739652635260524031862132a0a940974086b961a5a675957487a396a375a392a390a39873a273527381732173a0735073a65395439143635275a1a4715471a371637153714371974197317031) = box27686_31_gram834_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x706276916091619097409140961060a996b898b661a590a3a69398739652635260524031862132a0a940974086b961a5a675957487a396a375a392a390a39873a273527381732173a0735073a65395439143635275a1a4715471a371637153714371974197317031 box27686_31_gram834_run0_eq (box27686_31_gram834_run32_eq)

def box27686_31_gram834 : Tree 12 := .close 52 0x706276916091619097409140961060a996b898b661a590a3a69398739652635260524031862132a0a940974086b961a5a675957487a396a375a392a390a39873a273527381732173a0735073a65395439143635275a1a4715471a371637153714371974197317031
private theorem box27686_31_gram834_checked : box27686_31_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram833_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram834_run (by decide +kernel)

private def box27686_31_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram833_right.bind (run row27686Orientation.signs 31 0x529696a5957492a3a6935273a9539753956296526352547132a0a940957497a396a375a392a3a2735273a6539543635275a1a4715471a371637153714371))).map Grid.toRows)
private def box27686_31_gram835_run0 : Option (Grid 12) := box27686_31_gram835_run0Rows.map Grid.ofRows
private theorem box27686_31_gram835_run0_eq : (box27686_31_gram833_right.bind (run row27686Orientation.signs 31 0x529696a5957492a3a6935273a9539753956296526352547132a0a940957497a396a375a392a3a2735273a6539543635275a1a4715471a371637153714371)) = box27686_31_gram835_run0 := by decide +kernel

private theorem box27686_31_gram835_run : box27686_31_gram833_right.bind (run row27686Orientation.signs 31 0x529696a5957492a3a6935273a9539753956296526352547132a0a940957497a396a375a392a3a2735273a6539543635275a1a4715471a371637153714371) = box27686_31_gram835_run0 :=
  box27686_31_gram835_run0_eq

def box27686_31_gram835 : Tree 12 := .close 31 0x529696a5957492a3a6935273a9539753956296526352547132a0a940957497a396a375a392a3a2735273a6539543635275a1a4715471a371637153714371
private theorem box27686_31_gram835_checked : box27686_31_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram833_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram835_run (by decide +kernel)

def box27686_31_gram833 : Tree 12 := .split 44 0xa6757632635232a0a94090a3a2738273527332a0a94090a3a27332a0a9409840914090a38493a27332a0a940984090a3807384715371a0314031a940961061a587a375a38493a273a073a65391436352a371537143717031 1 7 (-80846566055899) box27686_31_gram834 box27686_31_gram835
private theorem box27686_31_gram833_checked : box27686_31_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram832_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram833_run box27686_31_gram833_left_eq box27686_31_gram833_right_eq box27686_31_gram834_checked box27686_31_gram835_checked

private def box27686_31_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram832_right.bind (run row27686Orientation.signs 24 0x21733210a675527321737632a9409610321061a590a32173a65363526052a03132a0a940a2735273a0735073a3717031))).map Grid.toRows)
private def box27686_31_gram836_run0 : Option (Grid 12) := box27686_31_gram836_run0Rows.map Grid.ofRows
private theorem box27686_31_gram836_run0_eq : (box27686_31_gram832_right.bind (run row27686Orientation.signs 24 0x21733210a675527321737632a9409610321061a590a32173a65363526052a03132a0a940a2735273a0735073a3717031)) = box27686_31_gram836_run0 := by decide +kernel

private theorem box27686_31_gram836_run : box27686_31_gram832_right.bind (run row27686Orientation.signs 24 0x21733210a675527321737632a9409610321061a590a32173a65363526052a03132a0a940a2735273a0735073a3717031) = box27686_31_gram836_run0 :=
  box27686_31_gram836_run0_eq

private def box27686_31_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram836_run0 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram836_left : Option (Grid 12) := box27686_31_gram836_leftRows.map Grid.ofRows
private theorem box27686_31_gram836_left_eq : splitChild? row27686Orientation.signs box27686_31_gram836_run0 0 0 1 7 (-80846566055899) false = box27686_31_gram836_left := by decide +kernel

private def box27686_31_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram836_run0 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram836_right : Option (Grid 12) := box27686_31_gram836_rightRows.map Grid.ofRows
private theorem box27686_31_gram836_right_eq : splitChild? row27686Orientation.signs box27686_31_gram836_run0 0 0 1 7 (-80846566055899) true = box27686_31_gram836_right := by decide +kernel

private def box27686_31_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram836_left.bind (run row27686Orientation.signs 29 0x92659574975395629652529696a392a3a2735273a653954363525471637153713270a940a67590a35273a07375a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_31_gram837_run0 : Option (Grid 12) := box27686_31_gram837_run0Rows.map Grid.ofRows
private theorem box27686_31_gram837_run0_eq : (box27686_31_gram836_left.bind (run row27686Orientation.signs 29 0x92659574975395629652529696a392a3a2735273a653954363525471637153713270a940a67590a35273a07375a1a471a3715371437170313210)) = box27686_31_gram837_run0 := by decide +kernel

private theorem box27686_31_gram837_run : box27686_31_gram836_left.bind (run row27686Orientation.signs 29 0x92659574975395629652529696a392a3a2735273a653954363525471637153713270a940a67590a35273a07375a1a471a3715371437170313210) = box27686_31_gram837_run0 :=
  box27686_31_gram837_run0_eq

def box27686_31_gram837 : Tree 12 := .close 29 0x92659574975395629652529696a392a3a2735273a653954363525471637153713270a940a67590a35273a07375a1a471a3715371437170313210
private theorem box27686_31_gram837_checked : box27686_31_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram836_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram837_run (by decide +kernel)

private def box27686_31_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram836_right.bind (run row27686Orientation.signs 32 0x5493956296529540529692a390a3a2735273965254715031403192a032a0a940957497a396a375a392a390a3a2735273a0735073a6539543635275a1a4715471a37163715371437170313210))).map Grid.toRows)
private def box27686_31_gram838_run0 : Option (Grid 12) := box27686_31_gram838_run0Rows.map Grid.ofRows
private theorem box27686_31_gram838_run0_eq : (box27686_31_gram836_right.bind (run row27686Orientation.signs 32 0x5493956296529540529692a390a3a2735273965254715031403192a032a0a940957497a396a375a392a390a3a2735273a0735073a6539543635275a1a4715471a37163715371437170313210)) = box27686_31_gram838_run0 := by decide +kernel

private def box27686_31_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram838_run0.bind (run row27686Orientation.signs 6 0x5493956296529540529692a3))).map Grid.toRows)
private def box27686_31_gram838_run32 : Option (Grid 12) := box27686_31_gram838_run32Rows.map Grid.ofRows
private theorem box27686_31_gram838_run32_eq : (box27686_31_gram838_run0.bind (run row27686Orientation.signs 6 0x5493956296529540529692a3)) = box27686_31_gram838_run32 := by decide +kernel

private theorem box27686_31_gram838_run : box27686_31_gram836_right.bind (run row27686Orientation.signs 38 0x5493956296529540529692a390a3a2735273965254715031403192a032a0a940957497a396a375a392a390a3a2735273a0735073a6539543635275a1a4715471a37163715371437170313210) = box27686_31_gram838_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x5493956296529540529692a390a3a2735273965254715031403192a032a0a940957497a396a375a392a390a3a2735273a0735073a6539543635275a1a4715471a37163715371437170313210 box27686_31_gram838_run0_eq (box27686_31_gram838_run32_eq)

def box27686_31_gram838 : Tree 12 := .close 38 0x5493956296529540529692a390a3a2735273965254715031403192a032a0a940957497a396a375a392a390a3a2735273a0735073a6539543635275a1a4715471a37163715371437170313210
private theorem box27686_31_gram838_checked : box27686_31_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram836_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram838_run (by decide +kernel)

def box27686_31_gram836 : Tree 12 := .split 24 0x21733210a675527321737632a9409610321061a590a32173a65363526052a03132a0a940a2735273a0735073a3717031 1 7 (-80846566055899) box27686_31_gram837 box27686_31_gram838
private theorem box27686_31_gram836_checked : box27686_31_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram832_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram836_run box27686_31_gram836_left_eq box27686_31_gram836_right_eq box27686_31_gram837_checked box27686_31_gram838_checked

def box27686_31_gram832 : Tree 12 := .split 8 0x6052527332102173507375a1a4712130 3 7 (-18770738986534) box27686_31_gram833 box27686_31_gram836
private theorem box27686_31_gram832_checked : box27686_31_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram824_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram832_run box27686_31_gram832_left_eq box27686_31_gram832_right_eq box27686_31_gram833_checked box27686_31_gram836_checked

def box27686_31_gram824 : Tree 12 := .split 15 0x63206052504164a55273985395435471537140313270914375a143717031 1 10 (130764448847996) box27686_31_gram825 box27686_31_gram832
theorem box27686_31_gram824_checked : box27686_31_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram808_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram824_run box27686_31_gram824_left_eq box27686_31_gram824_right_eq box27686_31_gram825_checked box27686_31_gram832_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
