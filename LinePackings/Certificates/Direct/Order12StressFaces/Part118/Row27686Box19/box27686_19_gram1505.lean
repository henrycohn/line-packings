module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1491_right.bind (run row27686Orientation.signs 4 0xa051923050737031))).map Grid.toRows)
private def box27686_19_gram1505_run0 : Option (Grid 12) := box27686_19_gram1505_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1505_run0_eq : (box27686_19_gram1491_right.bind (run row27686Orientation.signs 4 0xa051923050737031)) = box27686_19_gram1505_run0 := by decide +kernel

private theorem box27686_19_gram1505_run : box27686_19_gram1491_right.bind (run row27686Orientation.signs 4 0xa051923050737031) = box27686_19_gram1505_run0 :=
  box27686_19_gram1505_run0_eq

private def box27686_19_gram1505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1505_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram1505_left : Option (Grid 12) := box27686_19_gram1505_leftRows.map Grid.ofRows
private theorem box27686_19_gram1505_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1505_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram1505_left := by decide +kernel

private def box27686_19_gram1505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1505_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram1505_right : Option (Grid 12) := box27686_19_gram1505_rightRows.map Grid.ofRows
private theorem box27686_19_gram1505_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1505_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram1505_right := by decide +kernel

private def box27686_19_gram1506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1505_left.bind (run row27686Orientation.signs 18 0x81939840849398a084a0a940984080734031327084a787a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_19_gram1506_run0 : Option (Grid 12) := box27686_19_gram1506_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1506_run0_eq : (box27686_19_gram1505_left.bind (run row27686Orientation.signs 18 0x81939840849398a084a0a940984080734031327084a787a3a0739143a471a37143717031)) = box27686_19_gram1506_run0 := by decide +kernel

private theorem box27686_19_gram1506_run : box27686_19_gram1505_left.bind (run row27686Orientation.signs 18 0x81939840849398a084a0a940984080734031327084a787a3a0739143a471a37143717031) = box27686_19_gram1506_run0 :=
  box27686_19_gram1506_run0_eq

private def box27686_19_gram1506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1506_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1506_left : Option (Grid 12) := box27686_19_gram1506_leftRows.map Grid.ofRows
private theorem box27686_19_gram1506_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1506_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1506_left := by decide +kernel

private def box27686_19_gram1506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1506_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1506_right : Option (Grid 12) := box27686_19_gram1506_rightRows.map Grid.ofRows
private theorem box27686_19_gram1506_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1506_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1506_right := by decide +kernel

private def box27686_19_gram1507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1506_left.bind (run row27686Orientation.signs 32 0xb1626152b2812180b19882a7b19752b6b785b26591749783b27382738173807387a185a1b781873180319840b398b198b597b18481939173b781957185718471874197319031849098409174b7939783b183807387a184a181939173b398b1849174978387a198408493819352739843537184a0a073807387a175a1a471a371a051))).map Grid.toRows)
private def box27686_19_gram1507_run0 : Option (Grid 12) := box27686_19_gram1507_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1507_run0_eq : (box27686_19_gram1506_left.bind (run row27686Orientation.signs 32 0xb1626152b2812180b19882a7b19752b6b785b26591749783b27382738173807387a185a1b781873180319840b398b198b597b18481939173b781957185718471874197319031849098409174b7939783b183807387a184a181939173b398b1849174978387a198408493819352739843537184a0a073807387a175a1a471a371a051)) = box27686_19_gram1507_run0 := by decide +kernel

private def box27686_19_gram1507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1507_run0.bind (run row27686Orientation.signs 32 0xb1626152b2812180b19882a7b19752b6b785b26591749783b27382738173807387a185a1b781873180319840b398b198b597b18481939173b7819571857184718741))).map Grid.toRows)
private def box27686_19_gram1507_run32 : Option (Grid 12) := box27686_19_gram1507_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1507_run32_eq : (box27686_19_gram1507_run0.bind (run row27686Orientation.signs 32 0xb1626152b2812180b19882a7b19752b6b785b26591749783b27382738173807387a185a1b781873180319840b398b198b597b18481939173b7819571857184718741)) = box27686_19_gram1507_run32 := by decide +kernel

private def box27686_19_gram1507_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1507_run32.bind (run row27686Orientation.signs 1 0xb162))).map Grid.toRows)
private def box27686_19_gram1507_run64 : Option (Grid 12) := box27686_19_gram1507_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1507_run64_eq : (box27686_19_gram1507_run32.bind (run row27686Orientation.signs 1 0xb162)) = box27686_19_gram1507_run64 := by decide +kernel

private theorem box27686_19_gram1507_run : box27686_19_gram1506_left.bind (run row27686Orientation.signs 65 0xb1626152b2812180b19882a7b19752b6b785b26591749783b27382738173807387a185a1b781873180319840b398b198b597b18481939173b781957185718471874197319031849098409174b7939783b183807387a184a181939173b398b1849174978387a198408493819352739843537184a0a073807387a175a1a471a371a051) = box27686_19_gram1507_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb1626152b2812180b19882a7b19752b6b785b26591749783b27382738173807387a185a1b781873180319840b398b198b597b18481939173b781957185718471874197319031849098409174b7939783b183807387a184a181939173b398b1849174978387a198408493819352739843537184a0a073807387a175a1a471a371a051 box27686_19_gram1507_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb1626152b2812180b19882a7b19752b6b785b26591749783b27382738173807387a185a1b781873180319840b398b198b597b18481939173b7819571857184718741 box27686_19_gram1507_run32_eq (box27686_19_gram1507_run64_eq))

def box27686_19_gram1507 : Tree 12 := .close 65 0xb1626152b2812180b19882a7b19752b6b785b26591749783b27382738173807387a185a1b781873180319840b398b198b597b18481939173b781957185718471874197319031849098409174b7939783b183807387a184a181939173b398b1849174978387a198408493819352739843537184a0a073807387a175a1a471a371a051
private theorem box27686_19_gram1507_checked : box27686_19_gram1507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1506_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1507_run (by decide +kernel)

private def box27686_19_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1506_right.bind (run row27686Orientation.signs 18 0x984387a184a081938073a0515031984091435471537184a043a787a375a1a471a371a051))).map Grid.toRows)
private def box27686_19_gram1508_run0 : Option (Grid 12) := box27686_19_gram1508_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1508_run0_eq : (box27686_19_gram1506_right.bind (run row27686Orientation.signs 18 0x984387a184a081938073a0515031984091435471537184a043a787a375a1a471a371a051)) = box27686_19_gram1508_run0 := by decide +kernel

private theorem box27686_19_gram1508_run : box27686_19_gram1506_right.bind (run row27686Orientation.signs 18 0x984387a184a081938073a0515031984091435471537184a043a787a375a1a471a371a051) = box27686_19_gram1508_run0 :=
  box27686_19_gram1508_run0_eq

private def box27686_19_gram1508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1508_run0 0 0 3 7 (82590452853486) false).map Grid.toRows)
private def box27686_19_gram1508_left : Option (Grid 12) := box27686_19_gram1508_leftRows.map Grid.ofRows
private theorem box27686_19_gram1508_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1508_run0 0 0 3 7 (82590452853486) false = box27686_19_gram1508_left := by decide +kernel

private def box27686_19_gram1508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1508_run0 0 0 3 7 (82590452853486) true).map Grid.toRows)
private def box27686_19_gram1508_right : Option (Grid 12) := box27686_19_gram1508_rightRows.map Grid.ofRows
private theorem box27686_19_gram1508_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1508_run0 0 0 3 7 (82590452853486) true = box27686_19_gram1508_right := by decide +kernel

private def box27686_19_gram1509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1508_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718621762196b861a5a653769263528621984096b882a763726152957184718741862184a0984092a397838273527380737692615287a1874184a092a032a0a9409740849381939783a27352732173807391439043327043a7a983a37153717031))).map Grid.toRows)
private def box27686_19_gram1509_run0 : Option (Grid 12) := box27686_19_gram1509_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1509_run0_eq : (box27686_19_gram1508_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718621762196b861a5a653769263528621984096b882a763726152957184718741862184a0984092a397838273527380737692615287a1874184a092a032a0a9409740849381939783a27352732173807391439043327043a7a983a37153717031)) = box27686_19_gram1509_run0 := by decide +kernel

private def box27686_19_gram1509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1509_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b69675637596718621762196b861a5a653769263528621984096b882a763726152957184718741))).map Grid.toRows)
private def box27686_19_gram1509_run32 : Option (Grid 12) := box27686_19_gram1509_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1509_run32_eq : (box27686_19_gram1509_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b69675637596718621762196b861a5a653769263528621984096b882a763726152957184718741)) = box27686_19_gram1509_run32 := by decide +kernel

private theorem box27686_19_gram1509_run : box27686_19_gram1508_left.bind (run row27686Orientation.signs 55 0x63b996b8b39898b69675637596718621762196b861a5a653769263528621984096b882a763726152957184718741862184a0984092a397838273527380737692615287a1874184a092a032a0a9409740849381939783a27352732173807391439043327043a7a983a37153717031) = box27686_19_gram1509_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b69675637596718621762196b861a5a653769263528621984096b882a763726152957184718741862184a0984092a397838273527380737692615287a1874184a092a032a0a9409740849381939783a27352732173807391439043327043a7a983a37153717031 box27686_19_gram1509_run0_eq (box27686_19_gram1509_run32_eq)

def box27686_19_gram1509 : Tree 12 := .close 55 0x63b996b8b39898b69675637596718621762196b861a5a653769263528621984096b882a763726152957184718741862184a0984092a397838273527380737692615287a1874184a092a032a0a9409740849381939783a27352732173807391439043327043a7a983a37153717031
private theorem box27686_19_gram1509_checked : box27686_19_gram1509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1508_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1509_run (by decide +kernel)

private def box27686_19_gram1510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1508_right.bind (run row27686Orientation.signs 32 0xb094b453b562b0626052b481b281b398b19852b6b265b2819840b19882a7b597b197b184b7819571874184a09840b184b7939783b1838273807387a1874184a09740b39884938193978352732173807398439143904387a1a0515031403184a0327043a732a78193a0738073a37153717031))).map Grid.toRows)
private def box27686_19_gram1510_run0 : Option (Grid 12) := box27686_19_gram1510_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1510_run0_eq : (box27686_19_gram1508_right.bind (run row27686Orientation.signs 32 0xb094b453b562b0626052b481b281b398b19852b6b265b2819840b19882a7b597b197b184b7819571874184a09840b184b7939783b1838273807387a1874184a09740b39884938193978352732173807398439143904387a1a0515031403184a0327043a732a78193a0738073a37153717031)) = box27686_19_gram1510_run0 := by decide +kernel

private def box27686_19_gram1510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1510_run0.bind (run row27686Orientation.signs 25 0xb094b453b562b0626052b481b281b398b19852b6b265b2819840b19882a7b597b197b184b7819571874184a09840b184b793))).map Grid.toRows)
private def box27686_19_gram1510_run32 : Option (Grid 12) := box27686_19_gram1510_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1510_run32_eq : (box27686_19_gram1510_run0.bind (run row27686Orientation.signs 25 0xb094b453b562b0626052b481b281b398b19852b6b265b2819840b19882a7b597b197b184b7819571874184a09840b184b793)) = box27686_19_gram1510_run32 := by decide +kernel

private theorem box27686_19_gram1510_run : box27686_19_gram1508_right.bind (run row27686Orientation.signs 57 0xb094b453b562b0626052b481b281b398b19852b6b265b2819840b19882a7b597b197b184b7819571874184a09840b184b7939783b1838273807387a1874184a09740b39884938193978352732173807398439143904387a1a0515031403184a0327043a732a78193a0738073a37153717031) = box27686_19_gram1510_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb094b453b562b0626052b481b281b398b19852b6b265b2819840b19882a7b597b197b184b7819571874184a09840b184b7939783b1838273807387a1874184a09740b39884938193978352732173807398439143904387a1a0515031403184a0327043a732a78193a0738073a37153717031 box27686_19_gram1510_run0_eq (box27686_19_gram1510_run32_eq)

def box27686_19_gram1510 : Tree 12 := .close 57 0xb094b453b562b0626052b481b281b398b19852b6b265b2819840b19882a7b597b197b184b7819571874184a09840b184b7939783b1838273807387a1874184a09740b39884938193978352732173807398439143904387a1a0515031403184a0327043a732a78193a0738073a37153717031
private theorem box27686_19_gram1510_checked : box27686_19_gram1510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1508_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1510_run (by decide +kernel)

def box27686_19_gram1508 : Tree 12 := .split 18 0x984387a184a081938073a0515031984091435471537184a043a787a375a1a471a371a051 3 7 (82590452853486) box27686_19_gram1509 box27686_19_gram1510
private theorem box27686_19_gram1508_checked : box27686_19_gram1508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1506_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1508_run box27686_19_gram1508_left_eq box27686_19_gram1508_right_eq box27686_19_gram1509_checked box27686_19_gram1510_checked

def box27686_19_gram1506 : Tree 12 := .split 18 0x81939840849398a084a0a940984080734031327084a787a3a0739143a471a37143717031 1 10 (127148088925996) box27686_19_gram1507 box27686_19_gram1508
private theorem box27686_19_gram1506_checked : box27686_19_gram1506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1505_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1506_run box27686_19_gram1506_left_eq box27686_19_gram1506_right_eq box27686_19_gram1507_checked box27686_19_gram1508_checked

private def box27686_19_gram1511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1505_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_19_gram1511_run0 : Option (Grid 12) := box27686_19_gram1511_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1511_run0_eq : (box27686_19_gram1505_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_19_gram1511_run0 := by decide +kernel

private theorem box27686_19_gram1511_run : box27686_19_gram1505_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_19_gram1511_run0 :=
  box27686_19_gram1511_run0_eq

private def box27686_19_gram1511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1511_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1511_left : Option (Grid 12) := box27686_19_gram1511_leftRows.map Grid.ofRows
private theorem box27686_19_gram1511_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1511_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1511_left := by decide +kernel

private def box27686_19_gram1511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1511_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1511_right : Option (Grid 12) := box27686_19_gram1511_rightRows.map Grid.ofRows
private theorem box27686_19_gram1511_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1511_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1511_right := by decide +kernel

private def box27686_19_gram1512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1511_left.bind (run row27686Orientation.signs 16 0x7653984084938073637254714031984084a743a787a380a387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1512_run0 : Option (Grid 12) := box27686_19_gram1512_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1512_run0_eq : (box27686_19_gram1511_left.bind (run row27686Orientation.signs 16 0x7653984084938073637254714031984084a743a787a380a387a175a1a471a371)) = box27686_19_gram1512_run0 := by decide +kernel

private theorem box27686_19_gram1512_run : box27686_19_gram1511_left.bind (run row27686Orientation.signs 16 0x7653984084938073637254714031984084a743a787a380a387a175a1a471a371) = box27686_19_gram1512_run0 :=
  box27686_19_gram1512_run0_eq

private def box27686_19_gram1512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1512_run0 0 0 3 7 (82590452853486) false).map Grid.toRows)
private def box27686_19_gram1512_left : Option (Grid 12) := box27686_19_gram1512_leftRows.map Grid.ofRows
private theorem box27686_19_gram1512_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1512_run0 0 0 3 7 (82590452853486) false = box27686_19_gram1512_left := by decide +kernel

private def box27686_19_gram1512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1512_run0 0 0 3 7 (82590452853486) true).map Grid.toRows)
private def box27686_19_gram1512_right : Option (Grid 12) := box27686_19_gram1512_rightRows.map Grid.ofRows
private theorem box27686_19_gram1512_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1512_run0 0 0 3 7 (82590452853486) true = box27686_19_gram1512_right := by decide +kernel

private def box27686_19_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1512_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b86175967186217621984061a58073a6537692635287a1847192a0a940849381939783a27382735273217391439043637287a1973140313270984043a78193a983a0738073765391436372a072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1513_run0 : Option (Grid 12) := box27686_19_gram1513_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1513_run0_eq : (box27686_19_gram1512_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b86175967186217621984061a58073a6537692635287a1847192a0a940849381939783a27382735273217391439043637287a1973140313270984043a78193a983a0738073765391436372a072a371537143717031)) = box27686_19_gram1513_run0 := by decide +kernel

private def box27686_19_gram1513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1513_run0.bind (run row27686Orientation.signs 15 0x70627681608186b996b86175967186217621984061a58073a65376926352))).map Grid.toRows)
private def box27686_19_gram1513_run32 : Option (Grid 12) := box27686_19_gram1513_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1513_run32_eq : (box27686_19_gram1513_run0.bind (run row27686Orientation.signs 15 0x70627681608186b996b86175967186217621984061a58073a65376926352)) = box27686_19_gram1513_run32 := by decide +kernel

private theorem box27686_19_gram1513_run : box27686_19_gram1512_left.bind (run row27686Orientation.signs 47 0x70627681608186b996b86175967186217621984061a58073a6537692635287a1847192a0a940849381939783a27382735273217391439043637287a1973140313270984043a78193a983a0738073765391436372a072a371537143717031) = box27686_19_gram1513_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x70627681608186b996b86175967186217621984061a58073a6537692635287a1847192a0a940849381939783a27382735273217391439043637287a1973140313270984043a78193a983a0738073765391436372a072a371537143717031 box27686_19_gram1513_run0_eq (box27686_19_gram1513_run32_eq)

def box27686_19_gram1513 : Tree 12 := .close 47 0x70627681608186b996b86175967186217621984061a58073a6537692635287a1847192a0a940849381939783a27382735273217391439043637287a1973140313270984043a78193a983a0738073765391436372a072a371537143717031
private theorem box27686_19_gram1513_checked : box27686_19_gram1513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1512_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1513_run (by decide +kernel)

private def box27686_19_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1512_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718621762196b861a5a621862161a5a6536352984076926372957184a082a0978382738073769287a19541973192a081939783a273527321739143904340313270a94043a787a38493a983a073a072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1514_run0 : Option (Grid 12) := box27686_19_gram1514_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1514_run0_eq : (box27686_19_gram1512_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718621762196b861a5a621862161a5a6536352984076926372957184a082a0978382738073769287a19541973192a081939783a273527321739143904340313270a94043a787a38493a983a073a072a371537143717031)) = box27686_19_gram1514_run0 := by decide +kernel

private def box27686_19_gram1514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1514_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b69675637596718621762196b861a5a621862161a5a653635298407692))).map Grid.toRows)
private def box27686_19_gram1514_run32 : Option (Grid 12) := box27686_19_gram1514_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1514_run32_eq : (box27686_19_gram1514_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b69675637596718621762196b861a5a621862161a5a653635298407692)) = box27686_19_gram1514_run32 := by decide +kernel

private theorem box27686_19_gram1514_run : box27686_19_gram1512_right.bind (run row27686Orientation.signs 50 0x63b996b8b39898b69675637596718621762196b861a5a621862161a5a6536352984076926372957184a082a0978382738073769287a19541973192a081939783a273527321739143904340313270a94043a787a38493a983a073a072a371537143717031) = box27686_19_gram1514_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b69675637596718621762196b861a5a621862161a5a6536352984076926372957184a082a0978382738073769287a19541973192a081939783a273527321739143904340313270a94043a787a38493a983a073a072a371537143717031 box27686_19_gram1514_run0_eq (box27686_19_gram1514_run32_eq)

def box27686_19_gram1514 : Tree 12 := .close 50 0x63b996b8b39898b69675637596718621762196b861a5a621862161a5a6536352984076926372957184a082a0978382738073769287a19541973192a081939783a273527321739143904340313270a94043a787a38493a983a073a072a371537143717031
private theorem box27686_19_gram1514_checked : box27686_19_gram1514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1512_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1514_run (by decide +kernel)

def box27686_19_gram1512 : Tree 12 := .split 16 0x7653984084938073637254714031984084a743a787a380a387a175a1a471a371 3 7 (82590452853486) box27686_19_gram1513 box27686_19_gram1514
private theorem box27686_19_gram1512_checked : box27686_19_gram1512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1511_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1512_run box27686_19_gram1512_left_eq box27686_19_gram1512_right_eq box27686_19_gram1513_checked box27686_19_gram1514_checked

private def box27686_19_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1511_right.bind (run row27686Orientation.signs 11 0x98408073403184a743a787a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1515_run0 : Option (Grid 12) := box27686_19_gram1515_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1515_run0_eq : (box27686_19_gram1511_right.bind (run row27686Orientation.signs 11 0x98408073403184a743a787a3a07387a175a1a471a371)) = box27686_19_gram1515_run0 := by decide +kernel

private theorem box27686_19_gram1515_run : box27686_19_gram1511_right.bind (run row27686Orientation.signs 11 0x98408073403184a743a787a3a07387a175a1a471a371) = box27686_19_gram1515_run0 :=
  box27686_19_gram1515_run0_eq

private def box27686_19_gram1515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1515_run0 0 0 3 7 (82590452853486) false).map Grid.toRows)
private def box27686_19_gram1515_left : Option (Grid 12) := box27686_19_gram1515_leftRows.map Grid.ofRows
private theorem box27686_19_gram1515_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1515_run0 0 0 3 7 (82590452853486) false = box27686_19_gram1515_left := by decide +kernel

private def box27686_19_gram1515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1515_run0 0 0 3 7 (82590452853486) true).map Grid.toRows)
private def box27686_19_gram1515_right : Option (Grid 12) := box27686_19_gram1515_rightRows.map Grid.ofRows
private theorem box27686_19_gram1515_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1515_run0 0 0 3 7 (82590452853486) true = box27686_19_gram1515_right := by decide +kernel

private def box27686_19_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1515_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561759671957186217621984082a761a5978382738073a65376929672635287a1973184a092a08193a273527321738073984391439043637287a18471a0515031403184a03270a94043a732a787a384938193a98391439043a072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1516_run0 : Option (Grid 12) := box27686_19_gram1516_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1516_run0_eq : (box27686_19_gram1515_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561759671957186217621984082a761a5978382738073a65376929672635287a1973184a092a08193a273527321738073984391439043637287a18471a0515031403184a03270a94043a732a787a384938193a98391439043a072a371537143717031)) = box27686_19_gram1516_run0 := by decide +kernel

private def box27686_19_gram1516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1516_run0.bind (run row27686Orientation.signs 22 0x862186b996b898b6967561759671957186217621984082a761a5978382738073a65376929672635287a19731))).map Grid.toRows)
private def box27686_19_gram1516_run32 : Option (Grid 12) := box27686_19_gram1516_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1516_run32_eq : (box27686_19_gram1516_run0.bind (run row27686Orientation.signs 22 0x862186b996b898b6967561759671957186217621984082a761a5978382738073a65376929672635287a19731)) = box27686_19_gram1516_run32 := by decide +kernel

private theorem box27686_19_gram1516_run : box27686_19_gram1515_left.bind (run row27686Orientation.signs 54 0x862186b996b898b6967561759671957186217621984082a761a5978382738073a65376929672635287a1973184a092a08193a273527321738073984391439043637287a18471a0515031403184a03270a94043a732a787a384938193a98391439043a072a371537143717031) = box27686_19_gram1516_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x862186b996b898b6967561759671957186217621984082a761a5978382738073a65376929672635287a1973184a092a08193a273527321738073984391439043637287a18471a0515031403184a03270a94043a732a787a384938193a98391439043a072a371537143717031 box27686_19_gram1516_run0_eq (box27686_19_gram1516_run32_eq)

def box27686_19_gram1516 : Tree 12 := .close 54 0x862186b996b898b6967561759671957186217621984082a761a5978382738073a65376929672635287a1973184a092a08193a273527321738073984391439043637287a18471a0515031403184a03270a94043a732a787a384938193a98391439043a072a371537143717031
private theorem box27686_19_gram1516_checked : box27686_19_gram1516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1515_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1516_run (by decide +kernel)

private def box27686_19_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1515_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617586217621984061a582738073a6537653635287a19571973184a0213021a784938193a2735273807391439043637240313270984043a732a787a3a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_19_gram1517_run0 : Option (Grid 12) := box27686_19_gram1517_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1517_run0_eq : (box27686_19_gram1515_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617586217621984061a582738073a6537653635287a19571973184a0213021a784938193a2735273807391439043637240313270984043a732a787a3a0738073a072a371537143717031)) = box27686_19_gram1517_run0 := by decide +kernel

private def box27686_19_gram1517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1517_run0.bind (run row27686Orientation.signs 10 0x862186b996b898b69675617586217621984061a5))).map Grid.toRows)
private def box27686_19_gram1517_run32 : Option (Grid 12) := box27686_19_gram1517_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1517_run32_eq : (box27686_19_gram1517_run0.bind (run row27686Orientation.signs 10 0x862186b996b898b69675617586217621984061a5)) = box27686_19_gram1517_run32 := by decide +kernel

private theorem box27686_19_gram1517_run : box27686_19_gram1515_right.bind (run row27686Orientation.signs 42 0x862186b996b898b69675617586217621984061a582738073a6537653635287a19571973184a0213021a784938193a2735273807391439043637240313270984043a732a787a3a0738073a072a371537143717031) = box27686_19_gram1517_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x862186b996b898b69675617586217621984061a582738073a6537653635287a19571973184a0213021a784938193a2735273807391439043637240313270984043a732a787a3a0738073a072a371537143717031 box27686_19_gram1517_run0_eq (box27686_19_gram1517_run32_eq)

def box27686_19_gram1517 : Tree 12 := .close 42 0x862186b996b898b69675617586217621984061a582738073a6537653635287a19571973184a0213021a784938193a2735273807391439043637240313270984043a732a787a3a0738073a072a371537143717031
private theorem box27686_19_gram1517_checked : box27686_19_gram1517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1515_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1517_run (by decide +kernel)

def box27686_19_gram1515 : Tree 12 := .split 11 0x98408073403184a743a787a3a07387a175a1a471a371 3 7 (82590452853486) box27686_19_gram1516 box27686_19_gram1517
private theorem box27686_19_gram1515_checked : box27686_19_gram1515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1511_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1515_run box27686_19_gram1515_left_eq box27686_19_gram1515_right_eq box27686_19_gram1516_checked box27686_19_gram1517_checked

def box27686_19_gram1511 : Tree 12 := .split 2 0x32707031 1 10 (127148088925996) box27686_19_gram1512 box27686_19_gram1515
private theorem box27686_19_gram1511_checked : box27686_19_gram1511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1505_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1511_run box27686_19_gram1511_left_eq box27686_19_gram1511_right_eq box27686_19_gram1512_checked box27686_19_gram1515_checked

def box27686_19_gram1505 : Tree 12 := .split 4 0xa051923050737031 1 7 (-58290243255845) box27686_19_gram1506 box27686_19_gram1511
theorem box27686_19_gram1505_checked : box27686_19_gram1505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1491_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1505_run box27686_19_gram1505_left_eq box27686_19_gram1505_right_eq box27686_19_gram1506_checked box27686_19_gram1511_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
