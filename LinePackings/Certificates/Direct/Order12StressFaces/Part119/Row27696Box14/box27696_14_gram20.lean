module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box14.Bounds

/-! # Gram checks for row 27696 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27696_14_gram20_run : box27696_14_gram19_left.bind (run row27696Orientation.signs 0 0x0) = box27696_14_gram19_left :=
  run_from_zero row27696Orientation.signs 0 box27696_14_gram19_left

private def box27696_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram19_left 0 0 6 7 (46196566651278) false).map Grid.toRows)
private def box27696_14_gram20_left : Option (Grid 12) := box27696_14_gram20_leftRows.map Grid.ofRows
private theorem box27696_14_gram20_left_eq : splitChild? row27696Orientation.signs box27696_14_gram19_left 0 0 6 7 (46196566651278) false = box27696_14_gram20_left := by decide +kernel

private def box27696_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram19_left 0 0 6 7 (46196566651278) true).map Grid.toRows)
private def box27696_14_gram20_right : Option (Grid 12) := box27696_14_gram20_rightRows.map Grid.ofRows
private theorem box27696_14_gram20_right_eq : splitChild? row27696Orientation.signs box27696_14_gram19_left 0 0 6 7 (46196566651278) true = box27696_14_gram20_right := by decide +kernel

private def box27696_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram20_left.bind (run row27696Orientation.signs 25 0x75ba63b973b8b576b376756363b973b8b376327663b973b8b37663b973b8b37663b973b8b37663b9b296b376927697b67386))).map Grid.toRows)
private def box27696_14_gram21_run0 : Option (Grid 12) := box27696_14_gram21_run0Rows.map Grid.ofRows
private theorem box27696_14_gram21_run0_eq : (box27696_14_gram20_left.bind (run row27696Orientation.signs 25 0x75ba63b973b8b576b376756363b973b8b376327663b973b8b37663b973b8b37663b973b8b37663b9b296b376927697b67386)) = box27696_14_gram21_run0 := by decide +kernel

private theorem box27696_14_gram21_run : box27696_14_gram20_left.bind (run row27696Orientation.signs 25 0x75ba63b973b8b576b376756363b973b8b376327663b973b8b37663b973b8b37663b973b8b37663b9b296b376927697b67386) = box27696_14_gram21_run0 :=
  box27696_14_gram21_run0_eq

private def box27696_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram21_run0 0 0 7 11 (-98537806840591) false).map Grid.toRows)
private def box27696_14_gram21_left : Option (Grid 12) := box27696_14_gram21_leftRows.map Grid.ofRows
private theorem box27696_14_gram21_left_eq : splitChild? row27696Orientation.signs box27696_14_gram21_run0 0 0 7 11 (-98537806840591) false = box27696_14_gram21_left := by decide +kernel

private def box27696_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram21_run0 0 0 7 11 (-98537806840591) true).map Grid.toRows)
private def box27696_14_gram21_right : Option (Grid 12) := box27696_14_gram21_rightRows.map Grid.ofRows
private theorem box27696_14_gram21_right_eq : splitChild? row27696Orientation.signs box27696_14_gram21_run0 0 0 7 11 (-98537806840591) true = box27696_14_gram21_right := by decide +kernel

private def box27696_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram21_left.bind (run row27696Orientation.signs 32 0x2196217661a59174a1936172762192a071b8a098b1768176217691a561a5a0657194b193a1938163985360727051503195865386718691a561a5a1938073756398537162706285ba95b6b576537691a575a3a9b695b6b5a67386a186537663a56185a365a16560835083807398638563a65385ba75baa3b873b8a8b7a6b786b7b576))).map Grid.toRows)
private def box27696_14_gram22_run0 : Option (Grid 12) := box27696_14_gram22_run0Rows.map Grid.ofRows
private theorem box27696_14_gram22_run0_eq : (box27696_14_gram21_left.bind (run row27696Orientation.signs 32 0x2196217661a59174a1936172762192a071b8a098b1768176217691a561a5a0657194b193a1938163985360727051503195865386718691a561a5a1938073756398537162706285ba95b6b576537691a575a3a9b695b6b5a67386a186537663a56185a365a16560835083807398638563a65385ba75baa3b873b8a8b7a6b786b7b576)) = box27696_14_gram22_run0 := by decide +kernel

private def box27696_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram22_run0.bind (run row27696Orientation.signs 32 0x2196217661a59174a1936172762192a071b8a098b1768176217691a561a5a0657194b193a1938163985360727051503195865386718691a561a5a193807375639853))).map Grid.toRows)
private def box27696_14_gram22_run32 : Option (Grid 12) := box27696_14_gram22_run32Rows.map Grid.ofRows
private theorem box27696_14_gram22_run32_eq : (box27696_14_gram22_run0.bind (run row27696Orientation.signs 32 0x2196217661a59174a1936172762192a071b8a098b1768176217691a561a5a0657194b193a1938163985360727051503195865386718691a561a5a193807375639853)) = box27696_14_gram22_run32 := by decide +kernel

private def box27696_14_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram22_run32.bind (run row27696Orientation.signs 1 0x2196))).map Grid.toRows)
private def box27696_14_gram22_run64 : Option (Grid 12) := box27696_14_gram22_run64Rows.map Grid.ofRows
private theorem box27696_14_gram22_run64_eq : (box27696_14_gram22_run32.bind (run row27696Orientation.signs 1 0x2196)) = box27696_14_gram22_run64 := by decide +kernel

private theorem box27696_14_gram22_run : box27696_14_gram21_left.bind (run row27696Orientation.signs 65 0x2196217661a59174a1936172762192a071b8a098b1768176217691a561a5a0657194b193a1938163985360727051503195865386718691a561a5a1938073756398537162706285ba95b6b576537691a575a3a9b695b6b5a67386a186537663a56185a365a16560835083807398638563a65385ba75baa3b873b8a8b7a6b786b7b576) = box27696_14_gram22_run64 :=
  run_from_eq row27696Orientation.signs 32 33 0x2196217661a59174a1936172762192a071b8a098b1768176217691a561a5a0657194b193a1938163985360727051503195865386718691a561a5a1938073756398537162706285ba95b6b576537691a575a3a9b695b6b5a67386a186537663a56185a365a16560835083807398638563a65385ba75baa3b873b8a8b7a6b786b7b576 box27696_14_gram22_run0_eq (run_from_eq row27696Orientation.signs 32 1 0x2196217661a59174a1936172762192a071b8a098b1768176217691a561a5a0657194b193a1938163985360727051503195865386718691a561a5a193807375639853 box27696_14_gram22_run32_eq (box27696_14_gram22_run64_eq))

def box27696_14_gram22 : Tree 12 := .close 65 0x2196217661a59174a1936172762192a071b8a098b1768176217691a561a5a0657194b193a1938163985360727051503195865386718691a561a5a1938073756398537162706285ba95b6b576537691a575a3a9b695b6b5a67386a186537663a56185a365a16560835083807398638563a65385ba75baa3b873b8a8b7a6b786b7b576
private theorem box27696_14_gram22_checked : box27696_14_gram22.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram22_run (by decide +kernel)

private def box27696_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram21_right.bind (run row27696Orientation.signs 32 0x719661a59174974161b9a1b871b891b6b176817661a571949174b193a13232a9a28791b67186b176217661a57194917492a3b1939173a13232a982b7a287b2967386718621766185917492a3856385ba63b982b7a287a9b6b2967186b576b376927682766185a36575a392a3b57385637563a65385ba75ba63b9a3b873b8a8b7a6b786b7a2b782b797b6b576b376b57382737563))).map Grid.toRows)
private def box27696_14_gram23_run0 : Option (Grid 12) := box27696_14_gram23_run0Rows.map Grid.ofRows
private theorem box27696_14_gram23_run0_eq : (box27696_14_gram21_right.bind (run row27696Orientation.signs 32 0x719661a59174974161b9a1b871b891b6b176817661a571949174b193a13232a9a28791b67186b176217661a57194917492a3b1939173a13232a982b7a287b2967386718621766185917492a3856385ba63b982b7a287a9b6b2967186b576b376927682766185a36575a392a3b57385637563a65385ba75ba63b9a3b873b8a8b7a6b786b7a2b782b797b6b576b376b57382737563)) = box27696_14_gram23_run0 := by decide +kernel

private def box27696_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram23_run0.bind (run row27696Orientation.signs 32 0x719661a59174974161b9a1b871b891b6b176817661a571949174b193a13232a9a28791b67186b176217661a57194917492a3b1939173a13232a982b7a287b2967386718621766185917492a3856385ba63b982b7))).map Grid.toRows)
private def box27696_14_gram23_run32 : Option (Grid 12) := box27696_14_gram23_run32Rows.map Grid.ofRows
private theorem box27696_14_gram23_run32_eq : (box27696_14_gram23_run0.bind (run row27696Orientation.signs 32 0x719661a59174974161b9a1b871b891b6b176817661a571949174b193a13232a9a28791b67186b176217661a57194917492a3b1939173a13232a982b7a287b2967386718621766185917492a3856385ba63b982b7)) = box27696_14_gram23_run32 := by decide +kernel

private def box27696_14_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram23_run32.bind (run row27696Orientation.signs 10 0x719661a59174974161b9a1b871b891b6b1768176))).map Grid.toRows)
private def box27696_14_gram23_run64 : Option (Grid 12) := box27696_14_gram23_run64Rows.map Grid.ofRows
private theorem box27696_14_gram23_run64_eq : (box27696_14_gram23_run32.bind (run row27696Orientation.signs 10 0x719661a59174974161b9a1b871b891b6b1768176)) = box27696_14_gram23_run64 := by decide +kernel

private theorem box27696_14_gram23_run : box27696_14_gram21_right.bind (run row27696Orientation.signs 74 0x719661a59174974161b9a1b871b891b6b176817661a571949174b193a13232a9a28791b67186b176217661a57194917492a3b1939173a13232a982b7a287b2967386718621766185917492a3856385ba63b982b7a287a9b6b2967186b576b376927682766185a36575a392a3b57385637563a65385ba75ba63b9a3b873b8a8b7a6b786b7a2b782b797b6b576b376b57382737563) = box27696_14_gram23_run64 :=
  run_from_eq row27696Orientation.signs 32 42 0x719661a59174974161b9a1b871b891b6b176817661a571949174b193a13232a9a28791b67186b176217661a57194917492a3b1939173a13232a982b7a287b2967386718621766185917492a3856385ba63b982b7a287a9b6b2967186b576b376927682766185a36575a392a3b57385637563a65385ba75ba63b9a3b873b8a8b7a6b786b7a2b782b797b6b576b376b57382737563 box27696_14_gram23_run0_eq (run_from_eq row27696Orientation.signs 32 10 0x719661a59174974161b9a1b871b891b6b176817661a571949174b193a13232a9a28791b67186b176217661a57194917492a3b1939173a13232a982b7a287b2967386718621766185917492a3856385ba63b982b7 box27696_14_gram23_run32_eq (box27696_14_gram23_run64_eq))

def box27696_14_gram23 : Tree 12 := .close 74 0x719661a59174974161b9a1b871b891b6b176817661a571949174b193a13232a9a28791b67186b176217661a57194917492a3b1939173a13232a982b7a287b2967386718621766185917492a3856385ba63b982b7a287a9b6b2967186b576b376927682766185a36575a392a3b57385637563a65385ba75ba63b9a3b873b8a8b7a6b786b7a2b782b797b6b576b376b57382737563
private theorem box27696_14_gram23_checked : box27696_14_gram23.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram23_run (by decide +kernel)

def box27696_14_gram21 : Tree 12 := .split 25 0x75ba63b973b8b576b376756363b973b8b376327663b973b8b37663b973b8b37663b973b8b37663b9b296b376927697b67386 7 11 (-98537806840591) box27696_14_gram22 box27696_14_gram23
private theorem box27696_14_gram21_checked : box27696_14_gram21.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram21_run box27696_14_gram21_left_eq box27696_14_gram21_right_eq box27696_14_gram22_checked box27696_14_gram23_checked

private def box27696_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram20_right.bind (run row27696Orientation.signs 3 0x738675bab576))).map Grid.toRows)
private def box27696_14_gram24_run0 : Option (Grid 12) := box27696_14_gram24_run0Rows.map Grid.ofRows
private theorem box27696_14_gram24_run0_eq : (box27696_14_gram20_right.bind (run row27696Orientation.signs 3 0x738675bab576)) = box27696_14_gram24_run0 := by decide +kernel

private theorem box27696_14_gram24_run : box27696_14_gram20_right.bind (run row27696Orientation.signs 3 0x738675bab576) = box27696_14_gram24_run0 :=
  box27696_14_gram24_run0_eq

private def box27696_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram24_run0 0 0 7 11 (-98537806840591) false).map Grid.toRows)
private def box27696_14_gram24_left : Option (Grid 12) := box27696_14_gram24_leftRows.map Grid.ofRows
private theorem box27696_14_gram24_left_eq : splitChild? row27696Orientation.signs box27696_14_gram24_run0 0 0 7 11 (-98537806840591) false = box27696_14_gram24_left := by decide +kernel

private def box27696_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram24_run0 0 0 7 11 (-98537806840591) true).map Grid.toRows)
private def box27696_14_gram24_right : Option (Grid 12) := box27696_14_gram24_rightRows.map Grid.ofRows
private theorem box27696_14_gram24_right_eq : splitChild? row27696Orientation.signs box27696_14_gram24_run0 0 0 7 11 (-98537806840591) true = box27696_14_gram24_right := by decide +kernel

private def box27696_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram24_left.bind (run row27696Orientation.signs 31 0xa09563856185a07398537062a0615061603185baa9b695b67386a186b5766185a365608380738563a65385ba75baa3b873b8a8b7a6b786b797b6b576b376))).map Grid.toRows)
private def box27696_14_gram25_run0 : Option (Grid 12) := box27696_14_gram25_run0Rows.map Grid.ofRows
private theorem box27696_14_gram25_run0_eq : (box27696_14_gram24_left.bind (run row27696Orientation.signs 31 0xa09563856185a07398537062a0615061603185baa9b695b67386a186b5766185a365608380738563a65385ba75baa3b873b8a8b7a6b786b797b6b576b376)) = box27696_14_gram25_run0 := by decide +kernel

private theorem box27696_14_gram25_run : box27696_14_gram24_left.bind (run row27696Orientation.signs 31 0xa09563856185a07398537062a0615061603185baa9b695b67386a186b5766185a365608380738563a65385ba75baa3b873b8a8b7a6b786b797b6b576b376) = box27696_14_gram25_run0 :=
  box27696_14_gram25_run0_eq

private def box27696_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram25_run0 0 0 6 7 (54356664000116) false).map Grid.toRows)
private def box27696_14_gram25_left : Option (Grid 12) := box27696_14_gram25_leftRows.map Grid.ofRows
private theorem box27696_14_gram25_left_eq : splitChild? row27696Orientation.signs box27696_14_gram25_run0 0 0 6 7 (54356664000116) false = box27696_14_gram25_left := by decide +kernel

private def box27696_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram25_run0 0 0 6 7 (54356664000116) true).map Grid.toRows)
private def box27696_14_gram25_right : Option (Grid 12) := box27696_14_gram25_rightRows.map Grid.ofRows
private theorem box27696_14_gram25_right_eq : splitChild? row27696Orientation.signs box27696_14_gram25_run0 0 0 6 7 (54356664000116) true = box27696_14_gram25_right := by decide +kernel

private def box27696_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram25_left.bind (run row27696Orientation.signs 32 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba75ba5498a09884a7b187a18795867386538671869876b576b17691768176a0956385618571949754856375638163985354819031403185ba75baa4b7b49695865486738653867186b5764376917681764395648563856185719491748563756381639853548185ba75ba84a7a49795b6738653867186b5769176817663856185719485637563816385ba75baa4b7a9b6a48673867186b57691766385618571948563756385ba75ba63b9a6b786b7649797b673867186b576b376917675637162))).map Grid.toRows)
private def box27696_14_gram26_run0 : Option (Grid 12) := box27696_14_gram26_run0Rows.map Grid.ofRows
private theorem box27696_14_gram26_run0_eq : (box27696_14_gram25_left.bind (run row27696Orientation.signs 32 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba75ba5498a09884a7b187a18795867386538671869876b576b17691768176a0956385618571949754856375638163985354819031403185ba75baa4b7b49695865486738653867186b5764376917681764395648563856185719491748563756381639853548185ba75ba84a7a49795b6738653867186b5769176817663856185719485637563816385ba75baa4b7a9b6a48673867186b57691766385618571948563756385ba75ba63b9a6b786b7649797b673867186b576b376917675637162)) = box27696_14_gram26_run0 := by decide +kernel

private def box27696_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram26_run0.bind (run row27696Orientation.signs 32 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba75ba5498a09884a7b187a18795867386538671869876b576b17691768176a0956385618571949754856375638163985354819031403185ba75baa4b7b49695865486738653867186b5764376917681764395648563856185719491748563756381639853548185ba75ba84a7a49795b6738653867186b5769176817663856185))).map Grid.toRows)
private def box27696_14_gram26_run32 : Option (Grid 12) := box27696_14_gram26_run32Rows.map Grid.ofRows
private theorem box27696_14_gram26_run32_eq : (box27696_14_gram26_run0.bind (run row27696Orientation.signs 32 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba75ba5498a09884a7b187a18795867386538671869876b576b17691768176a0956385618571949754856375638163985354819031403185ba75baa4b7b49695865486738653867186b5764376917681764395648563856185719491748563756381639853548185ba75ba84a7a49795b6738653867186b5769176817663856185)) = box27696_14_gram26_run32 := by decide +kernel

private def box27696_14_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram26_run32.bind (run row27696Orientation.signs 32 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba75ba5498a09884a7b187a18795867386538671869876b576b17691768176a0956385618571949754856375638163985354819031403185ba75baa4b7b4969586))).map Grid.toRows)
private def box27696_14_gram26_run64 : Option (Grid 12) := box27696_14_gram26_run64Rows.map Grid.ofRows
private theorem box27696_14_gram26_run64_eq : (box27696_14_gram26_run32.bind (run row27696Orientation.signs 32 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba75ba5498a09884a7b187a18795867386538671869876b576b17691768176a0956385618571949754856375638163985354819031403185ba75baa4b7b4969586)) = box27696_14_gram26_run64 := by decide +kernel

private def box27696_14_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram26_run64.bind (run row27696Orientation.signs 32 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba))).map Grid.toRows)
private def box27696_14_gram26_run96 : Option (Grid 12) := box27696_14_gram26_run96Rows.map Grid.ofRows
private theorem box27696_14_gram26_run96_eq : (box27696_14_gram26_run64.bind (run row27696Orientation.signs 32 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba)) = box27696_14_gram26_run96 := by decide +kernel

private def box27696_14_gram26_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram26_run96.bind (run row27696Orientation.signs 3 0x419591757594))).map Grid.toRows)
private def box27696_14_gram26_run128 : Option (Grid 12) := box27696_14_gram26_run128Rows.map Grid.ofRows
private theorem box27696_14_gram26_run128_eq : (box27696_14_gram26_run96.bind (run row27696Orientation.signs 3 0x419591757594)) = box27696_14_gram26_run128 := by decide +kernel

private theorem box27696_14_gram26_run : box27696_14_gram25_left.bind (run row27696Orientation.signs 131 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba75ba5498a09884a7b187a18795867386538671869876b576b17691768176a0956385618571949754856375638163985354819031403185ba75baa4b7b49695865486738653867186b5764376917681764395648563856185719491748563756381639853548185ba75ba84a7a49795b6738653867186b5769176817663856185719485637563816385ba75baa4b7a9b6a48673867186b57691766385618571948563756385ba75ba63b9a6b786b7649797b673867186b576b376917675637162) = box27696_14_gram26_run128 :=
  run_from_eq row27696Orientation.signs 32 99 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba75ba5498a09884a7b187a18795867386538671869876b576b17691768176a0956385618571949754856375638163985354819031403185ba75baa4b7b49695865486738653867186b5764376917681764395648563856185719491748563756381639853548185ba75ba84a7a49795b6738653867186b5769176817663856185719485637563816385ba75baa4b7a9b6a48673867186b57691766385618571948563756385ba75ba63b9a6b786b7649797b673867186b576b376917675637162 box27696_14_gram26_run0_eq (run_from_eq row27696Orientation.signs 32 67 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba75ba5498a09884a7b187a18795867386538671869876b576b17691768176a0956385618571949754856375638163985354819031403185ba75baa4b7b49695865486738653867186b5764376917681764395648563856185719491748563756381639853548185ba75ba84a7a49795b6738653867186b5769176817663856185 box27696_14_gram26_run32_eq (run_from_eq row27696Orientation.signs 32 35 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba75ba5498a09884a7b187a18795867386538671869876b576b17691768176a0956385618571949754856375638163985354819031403185ba75baa4b7b4969586 box27696_14_gram26_run64_eq (run_from_eq row27696Orientation.signs 32 3 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba box27696_14_gram26_run96_eq (box27696_14_gram26_run128_eq))))

def box27696_14_gram26 : Tree 12 := .close 131 0x419591757594719491749754759154819571976185ba75ba71b8549884a795869876b576b1769176817661a5a17571949174975485637563816398535481b5716371a49085ba75ba5498a09884a7b187a18795867386538671869876b576b17691768176a0956385618571949754856375638163985354819031403185ba75baa4b7b49695865486738653867186b5764376917681764395648563856185719491748563756381639853548185ba75ba84a7a49795b6738653867186b5769176817663856185719485637563816385ba75baa4b7a9b6a48673867186b57691766385618571948563756385ba75ba63b9a6b786b7649797b673867186b576b376917675637162
private theorem box27696_14_gram26_checked : box27696_14_gram26.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram26_run (by decide +kernel)

private def box27696_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram25_right.bind (run row27696Orientation.signs 32 0x85ba75ba95b67386b5769176a3956385719491748563756385ba75ba73867186b5769176638561857194856385ba75baa9b695b6918671869876b5769853a49085ba75baa098a6b786b797b695b6b576))).map Grid.toRows)
private def box27696_14_gram27_run0 : Option (Grid 12) := box27696_14_gram27_run0Rows.map Grid.ofRows
private theorem box27696_14_gram27_run0_eq : (box27696_14_gram25_right.bind (run row27696Orientation.signs 32 0x85ba75ba95b67386b5769176a3956385719491748563756385ba75ba73867186b5769176638561857194856385ba75baa9b695b6918671869876b5769853a49085ba75baa098a6b786b797b695b6b576)) = box27696_14_gram27_run0 := by decide +kernel

private def box27696_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram27_run0.bind (run row27696Orientation.signs 8 0x85ba75ba95b67386b5769176a3956385))).map Grid.toRows)
private def box27696_14_gram27_run32 : Option (Grid 12) := box27696_14_gram27_run32Rows.map Grid.ofRows
private theorem box27696_14_gram27_run32_eq : (box27696_14_gram27_run0.bind (run row27696Orientation.signs 8 0x85ba75ba95b67386b5769176a3956385)) = box27696_14_gram27_run32 := by decide +kernel

private theorem box27696_14_gram27_run : box27696_14_gram25_right.bind (run row27696Orientation.signs 40 0x85ba75ba95b67386b5769176a3956385719491748563756385ba75ba73867186b5769176638561857194856385ba75baa9b695b6918671869876b5769853a49085ba75baa098a6b786b797b695b6b576) = box27696_14_gram27_run32 :=
  run_from_eq row27696Orientation.signs 32 8 0x85ba75ba95b67386b5769176a3956385719491748563756385ba75ba73867186b5769176638561857194856385ba75baa9b695b6918671869876b5769853a49085ba75baa098a6b786b797b695b6b576 box27696_14_gram27_run0_eq (box27696_14_gram27_run32_eq)

private def box27696_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram27_run32 0 0 7 11 (-103442195046805) false).map Grid.toRows)
private def box27696_14_gram27_left : Option (Grid 12) := box27696_14_gram27_leftRows.map Grid.ofRows
private theorem box27696_14_gram27_left_eq : splitChild? row27696Orientation.signs box27696_14_gram27_run32 0 0 7 11 (-103442195046805) false = box27696_14_gram27_left := by decide +kernel

private def box27696_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram27_run32 0 0 7 11 (-103442195046805) true).map Grid.toRows)
private def box27696_14_gram27_right : Option (Grid 12) := box27696_14_gram27_rightRows.map Grid.ofRows
private theorem box27696_14_gram27_right_eq : splitChild? row27696Orientation.signs box27696_14_gram27_run32 0 0 7 11 (-103442195046805) true = box27696_14_gram27_right := by decide +kernel

private def box27696_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram27_left.bind (run row27696Orientation.signs 32 0x8543548184614361534185a96498549884a743a7a497a9b697869586a3867386987661a5a395a985a185a193985385baa3b8a8b7a6b786b7a4b797b695b65386b576))).map Grid.toRows)
private def box27696_14_gram28_run0 : Option (Grid 12) := box27696_14_gram28_run0Rows.map Grid.ofRows
private theorem box27696_14_gram28_run0_eq : (box27696_14_gram27_left.bind (run row27696Orientation.signs 32 0x8543548184614361534185a96498549884a743a7a497a9b697869586a3867386987661a5a395a985a185a193985385baa3b8a8b7a6b786b7a4b797b695b65386b576)) = box27696_14_gram28_run0 := by decide +kernel

private def box27696_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram28_run0.bind (run row27696Orientation.signs 1 0x8543))).map Grid.toRows)
private def box27696_14_gram28_run32 : Option (Grid 12) := box27696_14_gram28_run32Rows.map Grid.ofRows
private theorem box27696_14_gram28_run32_eq : (box27696_14_gram28_run0.bind (run row27696Orientation.signs 1 0x8543)) = box27696_14_gram28_run32 := by decide +kernel

private theorem box27696_14_gram28_run : box27696_14_gram27_left.bind (run row27696Orientation.signs 33 0x8543548184614361534185a96498549884a743a7a497a9b697869586a3867386987661a5a395a985a185a193985385baa3b8a8b7a6b786b7a4b797b695b65386b576) = box27696_14_gram28_run32 :=
  run_from_eq row27696Orientation.signs 32 1 0x8543548184614361534185a96498549884a743a7a497a9b697869586a3867386987661a5a395a985a185a193985385baa3b8a8b7a6b786b7a4b797b695b65386b576 box27696_14_gram28_run0_eq (box27696_14_gram28_run32_eq)

def box27696_14_gram28 : Tree 12 := .close 33 0x8543548184614361534185a96498549884a743a7a497a9b697869586a3867386987661a5a395a985a185a193985385baa3b8a8b7a6b786b7a4b797b695b65386b576
private theorem box27696_14_gram28_checked : box27696_14_gram28.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram28_run (by decide +kernel)

private def box27696_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram27_right.bind (run row27696Orientation.signs 32 0x817661a5719591849754a193756381639853548175ba85a9549884a7a497a9b69586a386738653869876b5769176817663856185719491748563985385ba75baa8b7a6b786b7a4b797b695b65386b57691a56385a1937563))).map Grid.toRows)
private def box27696_14_gram29_run0 : Option (Grid 12) := box27696_14_gram29_run0Rows.map Grid.ofRows
private theorem box27696_14_gram29_run0_eq : (box27696_14_gram27_right.bind (run row27696Orientation.signs 32 0x817661a5719591849754a193756381639853548175ba85a9549884a7a497a9b69586a386738653869876b5769176817663856185719491748563985385ba75baa8b7a6b786b7a4b797b695b65386b57691a56385a1937563)) = box27696_14_gram29_run0 := by decide +kernel

private def box27696_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram29_run0.bind (run row27696Orientation.signs 12 0x817661a5719591849754a193756381639853548175ba85a9))).map Grid.toRows)
private def box27696_14_gram29_run32 : Option (Grid 12) := box27696_14_gram29_run32Rows.map Grid.ofRows
private theorem box27696_14_gram29_run32_eq : (box27696_14_gram29_run0.bind (run row27696Orientation.signs 12 0x817661a5719591849754a193756381639853548175ba85a9)) = box27696_14_gram29_run32 := by decide +kernel

private theorem box27696_14_gram29_run : box27696_14_gram27_right.bind (run row27696Orientation.signs 44 0x817661a5719591849754a193756381639853548175ba85a9549884a7a497a9b69586a386738653869876b5769176817663856185719491748563985385ba75baa8b7a6b786b7a4b797b695b65386b57691a56385a1937563) = box27696_14_gram29_run32 :=
  run_from_eq row27696Orientation.signs 32 12 0x817661a5719591849754a193756381639853548175ba85a9549884a7a497a9b69586a386738653869876b5769176817663856185719491748563985385ba75baa8b7a6b786b7a4b797b695b65386b57691a56385a1937563 box27696_14_gram29_run0_eq (box27696_14_gram29_run32_eq)

def box27696_14_gram29 : Tree 12 := .close 44 0x817661a5719591849754a193756381639853548175ba85a9549884a7a497a9b69586a386738653869876b5769176817663856185719491748563985385ba75baa8b7a6b786b7a4b797b695b65386b57691a56385a1937563
private theorem box27696_14_gram29_checked : box27696_14_gram29.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram29_run (by decide +kernel)

def box27696_14_gram27 : Tree 12 := .split 40 0x85ba75ba95b67386b5769176a3956385719491748563756385ba75ba73867186b5769176638561857194856385ba75baa9b695b6918671869876b5769853a49085ba75baa098a6b786b797b695b6b576 7 11 (-103442195046805) box27696_14_gram28 box27696_14_gram29
private theorem box27696_14_gram27_checked : box27696_14_gram27.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram27_run box27696_14_gram27_left_eq box27696_14_gram27_right_eq box27696_14_gram28_checked box27696_14_gram29_checked

def box27696_14_gram25 : Tree 12 := .split 31 0xa09563856185a07398537062a0615061603185baa9b695b67386a186b5766185a365608380738563a65385ba75baa3b873b8a8b7a6b786b797b6b576b376 6 7 (54356664000116) box27696_14_gram26 box27696_14_gram27
private theorem box27696_14_gram25_checked : box27696_14_gram25.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram25_run box27696_14_gram25_left_eq box27696_14_gram25_right_eq box27696_14_gram26_checked box27696_14_gram27_checked

private def box27696_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram24_right.bind (run row27696Orientation.signs 18 0x63b97386b37663b9b37663b9b37663b97386b37685ba63b9a3b873b8a8b786b7b576b376))).map Grid.toRows)
private def box27696_14_gram30_run0 : Option (Grid 12) := box27696_14_gram30_run0Rows.map Grid.ofRows
private theorem box27696_14_gram30_run0_eq : (box27696_14_gram24_right.bind (run row27696Orientation.signs 18 0x63b97386b37663b9b37663b9b37663b97386b37685ba63b9a3b873b8a8b786b7b576b376)) = box27696_14_gram30_run0 := by decide +kernel

private theorem box27696_14_gram30_run : box27696_14_gram24_right.bind (run row27696Orientation.signs 18 0x63b97386b37663b9b37663b9b37663b97386b37685ba63b9a3b873b8a8b786b7b576b376) = box27696_14_gram30_run0 :=
  box27696_14_gram30_run0_eq

private def box27696_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram30_run0 0 0 6 7 (54356664000116) false).map Grid.toRows)
private def box27696_14_gram30_left : Option (Grid 12) := box27696_14_gram30_leftRows.map Grid.ofRows
private theorem box27696_14_gram30_left_eq : splitChild? row27696Orientation.signs box27696_14_gram30_run0 0 0 6 7 (54356664000116) false = box27696_14_gram30_left := by decide +kernel

private def box27696_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram30_run0 0 0 6 7 (54356664000116) true).map Grid.toRows)
private def box27696_14_gram30_right : Option (Grid 12) := box27696_14_gram30_rightRows.map Grid.ofRows
private theorem box27696_14_gram30_right_eq : splitChild? row27696Orientation.signs box27696_14_gram30_run0 0 0 6 7 (54356664000116) true = box27696_14_gram30_right := by decide +kernel

private def box27696_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram30_left.bind (run row27696Orientation.signs 32 0x9174976161b97186917661a571949174a1b87186b1769176817661a57194b193a19371869176618571949174856385ba63b9a9b67186b576b37691766185a365719491738563756385ba75ba63b9a6b786b797b673867186b576b376618585637563))).map Grid.toRows)
private def box27696_14_gram31_run0 : Option (Grid 12) := box27696_14_gram31_run0Rows.map Grid.ofRows
private theorem box27696_14_gram31_run0_eq : (box27696_14_gram30_left.bind (run row27696Orientation.signs 32 0x9174976161b97186917661a571949174a1b87186b1769176817661a57194b193a19371869176618571949174856385ba63b9a9b67186b576b37691766185a365719491738563756385ba75ba63b9a6b786b797b673867186b576b376618585637563)) = box27696_14_gram31_run0 := by decide +kernel

private def box27696_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram31_run0.bind (run row27696Orientation.signs 17 0x9174976161b97186917661a571949174a1b87186b1769176817661a57194b193a193))).map Grid.toRows)
private def box27696_14_gram31_run32 : Option (Grid 12) := box27696_14_gram31_run32Rows.map Grid.ofRows
private theorem box27696_14_gram31_run32_eq : (box27696_14_gram31_run0.bind (run row27696Orientation.signs 17 0x9174976161b97186917661a571949174a1b87186b1769176817661a57194b193a193)) = box27696_14_gram31_run32 := by decide +kernel

private theorem box27696_14_gram31_run : box27696_14_gram30_left.bind (run row27696Orientation.signs 49 0x9174976161b97186917661a571949174a1b87186b1769176817661a57194b193a19371869176618571949174856385ba63b9a9b67186b576b37691766185a365719491738563756385ba75ba63b9a6b786b797b673867186b576b376618585637563) = box27696_14_gram31_run32 :=
  run_from_eq row27696Orientation.signs 32 17 0x9174976161b97186917661a571949174a1b87186b1769176817661a57194b193a19371869176618571949174856385ba63b9a9b67186b576b37691766185a365719491738563756385ba75ba63b9a6b786b797b673867186b576b376618585637563 box27696_14_gram31_run0_eq (box27696_14_gram31_run32_eq)

def box27696_14_gram31 : Tree 12 := .close 49 0x9174976161b97186917661a571949174a1b87186b1769176817661a57194b193a19371869176618571949174856385ba63b9a9b67186b576b37691766185a365719491738563756385ba75ba63b9a6b786b797b673867186b576b376618585637563
private theorem box27696_14_gram31_checked : box27696_14_gram31.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram31_run (by decide +kernel)

private def box27696_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram30_right.bind (run row27696Orientation.signs 19 0x85ba9176719475ba63b97186b576b37691766185856385ba75ba7186b57675bab57686b797b6))).map Grid.toRows)
private def box27696_14_gram32_run0 : Option (Grid 12) := box27696_14_gram32_run0Rows.map Grid.ofRows
private theorem box27696_14_gram32_run0_eq : (box27696_14_gram30_right.bind (run row27696Orientation.signs 19 0x85ba9176719475ba63b97186b576b37691766185856385ba75ba7186b57675bab57686b797b6)) = box27696_14_gram32_run0 := by decide +kernel

private theorem box27696_14_gram32_run : box27696_14_gram30_right.bind (run row27696Orientation.signs 19 0x85ba9176719475ba63b97186b576b37691766185856385ba75ba7186b57675bab57686b797b6) = box27696_14_gram32_run0 :=
  box27696_14_gram32_run0_eq

private def box27696_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram32_run0 0 0 7 11 (-93633418634378) false).map Grid.toRows)
private def box27696_14_gram32_left : Option (Grid 12) := box27696_14_gram32_leftRows.map Grid.ofRows
private theorem box27696_14_gram32_left_eq : splitChild? row27696Orientation.signs box27696_14_gram32_run0 0 0 7 11 (-93633418634378) false = box27696_14_gram32_left := by decide +kernel

private def box27696_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_14_gram32_run0 0 0 7 11 (-93633418634378) true).map Grid.toRows)
private def box27696_14_gram32_right : Option (Grid 12) := box27696_14_gram32_rightRows.map Grid.ofRows
private theorem box27696_14_gram32_right_eq : splitChild? row27696Orientation.signs box27696_14_gram32_run0 0 0 7 11 (-93633418634378) true = box27696_14_gram32_right := by decide +kernel

private def box27696_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram32_left.bind (run row27696Orientation.signs 32 0x3196917661a571949174a193637197619741619773867186917661a5638571949174a19385baa9b6b5a67186b57691766185a36571949174856385ba75ba63b9a3b8a8b7a6b786b797b67186b576b376917661857194))).map Grid.toRows)
private def box27696_14_gram33_run0 : Option (Grid 12) := box27696_14_gram33_run0Rows.map Grid.ofRows
private theorem box27696_14_gram33_run0_eq : (box27696_14_gram32_left.bind (run row27696Orientation.signs 32 0x3196917661a571949174a193637197619741619773867186917661a5638571949174a19385baa9b6b5a67186b57691766185a36571949174856385ba75ba63b9a3b8a8b7a6b786b797b67186b576b376917661857194)) = box27696_14_gram33_run0 := by decide +kernel

private def box27696_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram33_run0.bind (run row27696Orientation.signs 11 0x3196917661a571949174a19363719761974161977386))).map Grid.toRows)
private def box27696_14_gram33_run32 : Option (Grid 12) := box27696_14_gram33_run32Rows.map Grid.ofRows
private theorem box27696_14_gram33_run32_eq : (box27696_14_gram33_run0.bind (run row27696Orientation.signs 11 0x3196917661a571949174a19363719761974161977386)) = box27696_14_gram33_run32 := by decide +kernel

private theorem box27696_14_gram33_run : box27696_14_gram32_left.bind (run row27696Orientation.signs 43 0x3196917661a571949174a193637197619741619773867186917661a5638571949174a19385baa9b6b5a67186b57691766185a36571949174856385ba75ba63b9a3b8a8b7a6b786b797b67186b576b376917661857194) = box27696_14_gram33_run32 :=
  run_from_eq row27696Orientation.signs 32 11 0x3196917661a571949174a193637197619741619773867186917661a5638571949174a19385baa9b6b5a67186b57691766185a36571949174856385ba75ba63b9a3b8a8b7a6b786b797b67186b576b376917661857194 box27696_14_gram33_run0_eq (box27696_14_gram33_run32_eq)

def box27696_14_gram33 : Tree 12 := .close 43 0x3196917661a571949174a193637197619741619773867186917661a5638571949174a19385baa9b6b5a67186b57691766185a36571949174856385ba75ba63b9a3b8a8b7a6b786b797b67186b576b376917661857194
private theorem box27696_14_gram33_checked : box27696_14_gram33.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box27696_14_gram33_run (by decide +kernel)

private def box27696_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_14_gram32_right.bind (run row27696Orientation.signs 18 0x719661a571949174a193a9b6718691766185a365719485baa3b8a8b7a6b786b797b6b576))).map Grid.toRows)
private def box27696_14_gram34_run0 : Option (Grid 12) := box27696_14_gram34_run0Rows.map Grid.ofRows
private theorem box27696_14_gram34_run0_eq : (box27696_14_gram32_right.bind (run row27696Orientation.signs 18 0x719661a571949174a193a9b6718691766185a365719485baa3b8a8b7a6b786b797b6b576)) = box27696_14_gram34_run0 := by decide +kernel

private theorem box27696_14_gram34_run : box27696_14_gram32_right.bind (run row27696Orientation.signs 18 0x719661a571949174a193a9b6718691766185a365719485baa3b8a8b7a6b786b797b6b576) = box27696_14_gram34_run0 :=
  box27696_14_gram34_run0_eq

def box27696_14_gram34 : Tree 12 := .close 18 0x719661a571949174a193a9b6718691766185a365719485baa3b8a8b7a6b786b797b6b576
private theorem box27696_14_gram34_checked : box27696_14_gram34.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box27696_14_gram34_run (by decide +kernel)

def box27696_14_gram32 : Tree 12 := .split 19 0x85ba9176719475ba63b97186b576b37691766185856385ba75ba7186b57675bab57686b797b6 7 11 (-93633418634378) box27696_14_gram33 box27696_14_gram34
private theorem box27696_14_gram32_checked : box27696_14_gram32.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram32_run box27696_14_gram32_left_eq box27696_14_gram32_right_eq box27696_14_gram33_checked box27696_14_gram34_checked

def box27696_14_gram30 : Tree 12 := .split 18 0x63b97386b37663b9b37663b9b37663b97386b37685ba63b9a3b873b8a8b786b7b576b376 6 7 (54356664000116) box27696_14_gram31 box27696_14_gram32
private theorem box27696_14_gram30_checked : box27696_14_gram30.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram30_run box27696_14_gram30_left_eq box27696_14_gram30_right_eq box27696_14_gram31_checked box27696_14_gram32_checked

def box27696_14_gram24 : Tree 12 := .split 3 0x738675bab576 7 11 (-98537806840591) box27696_14_gram25 box27696_14_gram30
private theorem box27696_14_gram24_checked : box27696_14_gram24.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box27696_14_gram24_run box27696_14_gram24_left_eq box27696_14_gram24_right_eq box27696_14_gram25_checked box27696_14_gram30_checked

def box27696_14_gram20 : Tree 12 := .split 0 0x0 6 7 (46196566651278) box27696_14_gram21 box27696_14_gram24
theorem box27696_14_gram20_checked : box27696_14_gram20.checkToFrom row27696Orientation.signs (fun _ => false) box27696_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box27696_14_gram20_run box27696_14_gram20_left_eq box27696_14_gram20_right_eq box27696_14_gram21_checked box27696_14_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
