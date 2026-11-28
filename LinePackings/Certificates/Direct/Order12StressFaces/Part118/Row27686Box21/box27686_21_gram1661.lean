module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1647_right.bind (run row27686Orientation.signs 2 0x92303270))).map Grid.toRows)
private def box27686_21_gram1661_run0 : Option (Grid 12) := box27686_21_gram1661_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1661_run0_eq : (box27686_21_gram1647_right.bind (run row27686Orientation.signs 2 0x92303270)) = box27686_21_gram1661_run0 := by decide +kernel

private theorem box27686_21_gram1661_run : box27686_21_gram1647_right.bind (run row27686Orientation.signs 2 0x92303270) = box27686_21_gram1661_run0 :=
  box27686_21_gram1661_run0_eq

private def box27686_21_gram1661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1661_run0 0 0 1 7 (-59244553927813) false).map Grid.toRows)
private def box27686_21_gram1661_left : Option (Grid 12) := box27686_21_gram1661_leftRows.map Grid.ofRows
private theorem box27686_21_gram1661_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1661_run0 0 0 1 7 (-59244553927813) false = box27686_21_gram1661_left := by decide +kernel

private def box27686_21_gram1661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1661_run0 0 0 1 7 (-59244553927813) true).map Grid.toRows)
private def box27686_21_gram1661_right : Option (Grid 12) := box27686_21_gram1661_rightRows.map Grid.ofRows
private theorem box27686_21_gram1661_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1661_run0 0 0 1 7 (-59244553927813) true = box27686_21_gram1661_right := by decide +kernel

private def box27686_21_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1661_left.bind (run row27686Orientation.signs 7 0x403132705073914375a143717031))).map Grid.toRows)
private def box27686_21_gram1662_run0 : Option (Grid 12) := box27686_21_gram1662_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1662_run0_eq : (box27686_21_gram1661_left.bind (run row27686Orientation.signs 7 0x403132705073914375a143717031)) = box27686_21_gram1662_run0 := by decide +kernel

private theorem box27686_21_gram1662_run : box27686_21_gram1661_left.bind (run row27686Orientation.signs 7 0x403132705073914375a143717031) = box27686_21_gram1662_run0 :=
  box27686_21_gram1662_run0_eq

private def box27686_21_gram1662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1662_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1662_left : Option (Grid 12) := box27686_21_gram1662_leftRows.map Grid.ofRows
private theorem box27686_21_gram1662_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1662_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1662_left := by decide +kernel

private def box27686_21_gram1662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1662_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1662_right : Option (Grid 12) := box27686_21_gram1662_rightRows.map Grid.ofRows
private theorem box27686_21_gram1662_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1662_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1662_right := by decide +kernel

private def box27686_21_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1662_left.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b562b781b281b571957187419731849021809840b19884a782a7b265b184917497838273807387a184a1b781a48187319031803184909840b59781939173b78195718471874197319031b198b1849174b7939783b183807387a19840b39881939173903184a0984091749783807387a181935273917384a0984091749783807387a184938193537198a0a94084a787a380a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_21_gram1663_run0 : Option (Grid 12) := box27686_21_gram1663_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1663_run0_eq : (box27686_21_gram1662_left.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b562b781b281b571957187419731849021809840b19884a782a7b265b184917497838273807387a184a1b781a48187319031803184909840b59781939173b78195718471874197319031b198b1849174b7939783b183807387a19840b39881939173903184a0984091749783807387a181935273917384a0984091749783807387a184938193537198a0a94084a787a380a3a07375a1a471a371a051)) = box27686_21_gram1663_run0 := by decide +kernel

private def box27686_21_gram1663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1663_run0.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b562b781b281b571957187419731849021809840b19884a782a7b265b184917497838273807387a184a1b781a48187319031803184909840b59781939173b78195718471874197319031b198b1849174b7939783b183807387a19840))).map Grid.toRows)
private def box27686_21_gram1663_run32 : Option (Grid 12) := box27686_21_gram1663_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1663_run32_eq : (box27686_21_gram1663_run0.bind (run row27686Orientation.signs 32 0x97b5b7959783b753b562b781b281b571957187419731849021809840b19884a782a7b265b184917497838273807387a184a1b781a48187319031803184909840b59781939173b78195718471874197319031b198b1849174b7939783b183807387a19840)) = box27686_21_gram1663_run32 := by decide +kernel

private def box27686_21_gram1663_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1663_run32.bind (run row27686Orientation.signs 18 0x97b5b7959783b753b562b781b281b571957187419731849021809840b19884a782a7b265))).map Grid.toRows)
private def box27686_21_gram1663_run64 : Option (Grid 12) := box27686_21_gram1663_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1663_run64_eq : (box27686_21_gram1663_run32.bind (run row27686Orientation.signs 18 0x97b5b7959783b753b562b781b281b571957187419731849021809840b19884a782a7b265)) = box27686_21_gram1663_run64 := by decide +kernel

private theorem box27686_21_gram1663_run : box27686_21_gram1662_left.bind (run row27686Orientation.signs 82 0x97b5b7959783b753b562b781b281b571957187419731849021809840b19884a782a7b265b184917497838273807387a184a1b781a48187319031803184909840b59781939173b78195718471874197319031b198b1849174b7939783b183807387a19840b39881939173903184a0984091749783807387a181935273917384a0984091749783807387a184938193537198a0a94084a787a380a3a07375a1a471a371a051) = box27686_21_gram1663_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x97b5b7959783b753b562b781b281b571957187419731849021809840b19884a782a7b265b184917497838273807387a184a1b781a48187319031803184909840b59781939173b78195718471874197319031b198b1849174b7939783b183807387a19840b39881939173903184a0984091749783807387a181935273917384a0984091749783807387a184938193537198a0a94084a787a380a3a07375a1a471a371a051 box27686_21_gram1663_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x97b5b7959783b753b562b781b281b571957187419731849021809840b19884a782a7b265b184917497838273807387a184a1b781a48187319031803184909840b59781939173b78195718471874197319031b198b1849174b7939783b183807387a19840 box27686_21_gram1663_run32_eq (box27686_21_gram1663_run64_eq))

def box27686_21_gram1663 : Tree 12 := .close 82 0x97b5b7959783b753b562b781b281b571957187419731849021809840b19884a782a7b265b184917497838273807387a184a1b781a48187319031803184909840b59781939173b78195718471874197319031b198b1849174b7939783b183807387a19840b39881939173903184a0984091749783807387a181935273917384a0984091749783807387a184938193537198a0a94084a787a380a3a07375a1a471a371a051
private theorem box27686_21_gram1663_checked : box27686_21_gram1663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1662_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1663_run (by decide +kernel)

private def box27686_21_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1662_right.bind (run row27686Orientation.signs 11 0x98a0a9408073403143a787a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_21_gram1664_run0 : Option (Grid 12) := box27686_21_gram1664_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1664_run0_eq : (box27686_21_gram1662_right.bind (run row27686Orientation.signs 11 0x98a0a9408073403143a787a3a07375a1a471a371a051)) = box27686_21_gram1664_run0 := by decide +kernel

private theorem box27686_21_gram1664_run : box27686_21_gram1662_right.bind (run row27686Orientation.signs 11 0x98a0a9408073403143a787a3a07375a1a471a371a051) = box27686_21_gram1664_run0 :=
  box27686_21_gram1664_run0_eq

private def box27686_21_gram1664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1664_run0 0 0 3 7 (83264449919583) false).map Grid.toRows)
private def box27686_21_gram1664_left : Option (Grid 12) := box27686_21_gram1664_leftRows.map Grid.ofRows
private theorem box27686_21_gram1664_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1664_run0 0 0 3 7 (83264449919583) false = box27686_21_gram1664_left := by decide +kernel

private def box27686_21_gram1664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1664_run0 0 0 3 7 (83264449919583) true).map Grid.toRows)
private def box27686_21_gram1664_right : Option (Grid 12) := box27686_21_gram1664_rightRows.map Grid.ofRows
private theorem box27686_21_gram1664_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1664_run0 0 0 3 7 (83264449919583) true = box27686_21_gram1664_right := by decide +kernel

private def box27686_21_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1664_left.bind (run row27686Orientation.signs 32 0x98b6967596718621762196b861a57692a6218621984082a761a5a6536352874163729783827352738073769287a1957184a092a032a0a940974092a381939783a2732173807398439143904387a1a051503184a03270a94043a784938193a98391439043a371537143717031))).map Grid.toRows)
private def box27686_21_gram1665_run0 : Option (Grid 12) := box27686_21_gram1665_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1665_run0_eq : (box27686_21_gram1664_left.bind (run row27686Orientation.signs 32 0x98b6967596718621762196b861a57692a6218621984082a761a5a6536352874163729783827352738073769287a1957184a092a032a0a940974092a381939783a2732173807398439143904387a1a051503184a03270a94043a784938193a98391439043a371537143717031)) = box27686_21_gram1665_run0 := by decide +kernel

private def box27686_21_gram1665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1665_run0.bind (run row27686Orientation.signs 22 0x98b6967596718621762196b861a57692a6218621984082a761a5a65363528741637297838273527380737692))).map Grid.toRows)
private def box27686_21_gram1665_run32 : Option (Grid 12) := box27686_21_gram1665_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1665_run32_eq : (box27686_21_gram1665_run0.bind (run row27686Orientation.signs 22 0x98b6967596718621762196b861a57692a6218621984082a761a5a65363528741637297838273527380737692)) = box27686_21_gram1665_run32 := by decide +kernel

private theorem box27686_21_gram1665_run : box27686_21_gram1664_left.bind (run row27686Orientation.signs 54 0x98b6967596718621762196b861a57692a6218621984082a761a5a6536352874163729783827352738073769287a1957184a092a032a0a940974092a381939783a2732173807398439143904387a1a051503184a03270a94043a784938193a98391439043a371537143717031) = box27686_21_gram1665_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b6967596718621762196b861a57692a6218621984082a761a5a6536352874163729783827352738073769287a1957184a092a032a0a940974092a381939783a2732173807398439143904387a1a051503184a03270a94043a784938193a98391439043a371537143717031 box27686_21_gram1665_run0_eq (box27686_21_gram1665_run32_eq)

def box27686_21_gram1665 : Tree 12 := .close 54 0x98b6967596718621762196b861a57692a6218621984082a761a5a6536352874163729783827352738073769287a1957184a092a032a0a940974092a381939783a2732173807398439143904387a1a051503184a03270a94043a784938193a98391439043a371537143717031
private theorem box27686_21_gram1665_checked : box27686_21_gram1665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1664_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1665_run (by decide +kernel)

private def box27686_21_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1664_right.bind (run row27686Orientation.signs 32 0x98b696758621762196b861a5a621862161a5a653635263729843769284a092a0a980984097838273807387a1957184a0a9409740849381939783a2735273217391439043a05150314031327043a732a7a37153717031))).map Grid.toRows)
private def box27686_21_gram1666_run0 : Option (Grid 12) := box27686_21_gram1666_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1666_run0_eq : (box27686_21_gram1664_right.bind (run row27686Orientation.signs 32 0x98b696758621762196b861a5a621862161a5a653635263729843769284a092a0a980984097838273807387a1957184a0a9409740849381939783a2735273217391439043a05150314031327043a732a7a37153717031)) = box27686_21_gram1666_run0 := by decide +kernel

private def box27686_21_gram1666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1666_run0.bind (run row27686Orientation.signs 11 0x98b696758621762196b861a5a621862161a5a6536352))).map Grid.toRows)
private def box27686_21_gram1666_run32 : Option (Grid 12) := box27686_21_gram1666_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1666_run32_eq : (box27686_21_gram1666_run0.bind (run row27686Orientation.signs 11 0x98b696758621762196b861a5a621862161a5a6536352)) = box27686_21_gram1666_run32 := by decide +kernel

private theorem box27686_21_gram1666_run : box27686_21_gram1664_right.bind (run row27686Orientation.signs 43 0x98b696758621762196b861a5a621862161a5a653635263729843769284a092a0a980984097838273807387a1957184a0a9409740849381939783a2735273217391439043a05150314031327043a732a7a37153717031) = box27686_21_gram1666_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b696758621762196b861a5a621862161a5a653635263729843769284a092a0a980984097838273807387a1957184a0a9409740849381939783a2735273217391439043a05150314031327043a732a7a37153717031 box27686_21_gram1666_run0_eq (box27686_21_gram1666_run32_eq)

def box27686_21_gram1666 : Tree 12 := .close 43 0x98b696758621762196b861a5a621862161a5a653635263729843769284a092a0a980984097838273807387a1957184a0a9409740849381939783a2735273217391439043a05150314031327043a732a7a37153717031
private theorem box27686_21_gram1666_checked : box27686_21_gram1666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1664_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1666_run (by decide +kernel)

def box27686_21_gram1664 : Tree 12 := .split 11 0x98a0a9408073403143a787a3a07375a1a471a371a051 3 7 (83264449919583) box27686_21_gram1665 box27686_21_gram1666
private theorem box27686_21_gram1664_checked : box27686_21_gram1664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1662_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1664_run box27686_21_gram1664_left_eq box27686_21_gram1664_right_eq box27686_21_gram1665_checked box27686_21_gram1666_checked

def box27686_21_gram1662 : Tree 12 := .split 7 0x403132705073914375a143717031 1 10 (127832457398717) box27686_21_gram1663 box27686_21_gram1664
private theorem box27686_21_gram1662_checked : box27686_21_gram1662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1661_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1662_run box27686_21_gram1662_left_eq box27686_21_gram1662_right_eq box27686_21_gram1663_checked box27686_21_gram1664_checked

private def box27686_21_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1661_right.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_21_gram1667_run0 : Option (Grid 12) := box27686_21_gram1667_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1667_run0_eq : (box27686_21_gram1661_right.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_21_gram1667_run0 := by decide +kernel

private theorem box27686_21_gram1667_run : box27686_21_gram1661_right.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_21_gram1667_run0 :=
  box27686_21_gram1667_run0_eq

private def box27686_21_gram1667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1667_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1667_left : Option (Grid 12) := box27686_21_gram1667_leftRows.map Grid.ofRows
private theorem box27686_21_gram1667_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1667_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1667_left := by decide +kernel

private def box27686_21_gram1667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1667_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1667_right : Option (Grid 12) := box27686_21_gram1667_rightRows.map Grid.ofRows
private theorem box27686_21_gram1667_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1667_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1667_right := by decide +kernel

private def box27686_21_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1667_left.bind (run row27686Orientation.signs 14 0x87a1819398a0a940807391435471403143a787a3a07375a1a471a371))).map Grid.toRows)
private def box27686_21_gram1668_run0 : Option (Grid 12) := box27686_21_gram1668_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1668_run0_eq : (box27686_21_gram1667_left.bind (run row27686Orientation.signs 14 0x87a1819398a0a940807391435471403143a787a3a07375a1a471a371)) = box27686_21_gram1668_run0 := by decide +kernel

private theorem box27686_21_gram1668_run : box27686_21_gram1667_left.bind (run row27686Orientation.signs 14 0x87a1819398a0a940807391435471403143a787a3a07375a1a471a371) = box27686_21_gram1668_run0 :=
  box27686_21_gram1668_run0_eq

private def box27686_21_gram1668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1668_run0 0 0 3 7 (83264449919583) false).map Grid.toRows)
private def box27686_21_gram1668_left : Option (Grid 12) := box27686_21_gram1668_leftRows.map Grid.ofRows
private theorem box27686_21_gram1668_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1668_run0 0 0 3 7 (83264449919583) false = box27686_21_gram1668_left := by decide +kernel

private def box27686_21_gram1668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1668_run0 0 0 3 7 (83264449919583) true).map Grid.toRows)
private def box27686_21_gram1668_right : Option (Grid 12) := box27686_21_gram1668_rightRows.map Grid.ofRows
private theorem box27686_21_gram1668_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1668_run0 0 0 3 7 (83264449919583) true = box27686_21_gram1668_right := by decide +kernel

private def box27686_21_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1668_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967596718621762196b861a5a6218621984061a5a6537692635295718471978382738073637287a19541973184a092a084938193a273527321739143904376929731403192a03270a94043a7a9839783a273a0739043a072a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1669_run0 : Option (Grid 12) := box27686_21_gram1669_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1669_run0_eq : (box27686_21_gram1668_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967596718621762196b861a5a6218621984061a5a6537692635295718471978382738073637287a19541973184a092a084938193a273527321739143904376929731403192a03270a94043a7a9839783a273a0739043a072a3715371437170313270)) = box27686_21_gram1669_run0 := by decide +kernel

private def box27686_21_gram1669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1669_run0.bind (run row27686Orientation.signs 20 0x86b996b898b6967596718621762196b861a5a6218621984061a5a653769263529571847197838273))).map Grid.toRows)
private def box27686_21_gram1669_run32 : Option (Grid 12) := box27686_21_gram1669_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1669_run32_eq : (box27686_21_gram1669_run0.bind (run row27686Orientation.signs 20 0x86b996b898b6967596718621762196b861a5a6218621984061a5a653769263529571847197838273)) = box27686_21_gram1669_run32 := by decide +kernel

private theorem box27686_21_gram1669_run : box27686_21_gram1668_left.bind (run row27686Orientation.signs 52 0x86b996b898b6967596718621762196b861a5a6218621984061a5a6537692635295718471978382738073637287a19541973184a092a084938193a273527321739143904376929731403192a03270a94043a7a9839783a273a0739043a072a3715371437170313270) = box27686_21_gram1669_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b996b898b6967596718621762196b861a5a6218621984061a5a6537692635295718471978382738073637287a19541973184a092a084938193a273527321739143904376929731403192a03270a94043a7a9839783a273a0739043a072a3715371437170313270 box27686_21_gram1669_run0_eq (box27686_21_gram1669_run32_eq)

def box27686_21_gram1669 : Tree 12 := .close 52 0x86b996b898b6967596718621762196b861a5a6218621984061a5a6537692635295718471978382738073637287a19541973184a092a084938193a273527321739143904376929731403192a03270a94043a7a9839783a273a0739043a072a3715371437170313270
private theorem box27686_21_gram1669_checked : box27686_21_gram1669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1668_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1669_run (by decide +kernel)

private def box27686_21_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1668_right.bind (run row27686Orientation.signs 21 0x63727692978387a1973192a0a9408193a2735273914390434031327043a7a983a073a072a37153717031))).map Grid.toRows)
private def box27686_21_gram1670_run0 : Option (Grid 12) := box27686_21_gram1670_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1670_run0_eq : (box27686_21_gram1668_right.bind (run row27686Orientation.signs 21 0x63727692978387a1973192a0a9408193a2735273914390434031327043a7a983a073a072a37153717031)) = box27686_21_gram1670_run0 := by decide +kernel

private theorem box27686_21_gram1670_run : box27686_21_gram1668_right.bind (run row27686Orientation.signs 21 0x63727692978387a1973192a0a9408193a2735273914390434031327043a7a983a073a072a37153717031) = box27686_21_gram1670_run0 :=
  box27686_21_gram1670_run0_eq

private def box27686_21_gram1670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1670_run0 0 0 1 7 (-53528895305238) false).map Grid.toRows)
private def box27686_21_gram1670_left : Option (Grid 12) := box27686_21_gram1670_leftRows.map Grid.ofRows
private theorem box27686_21_gram1670_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1670_run0 0 0 1 7 (-53528895305238) false = box27686_21_gram1670_left := by decide +kernel

private def box27686_21_gram1670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1670_run0 0 0 1 7 (-53528895305238) true).map Grid.toRows)
private def box27686_21_gram1670_right : Option (Grid 12) := box27686_21_gram1670_rightRows.map Grid.ofRows
private theorem box27686_21_gram1670_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1670_run0 0 0 1 7 (-53528895305238) true = box27686_21_gram1670_right := by decide +kernel

private def box27686_21_gram1671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1670_left.bind (run row27686Orientation.signs 32 0x98b69675867597838573984387a185a196718621762184a082a043a761a581932173a0738073a653765395439143635287a175a195718571a4715471a37153714371))).map Grid.toRows)
private def box27686_21_gram1671_run0 : Option (Grid 12) := box27686_21_gram1671_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1671_run0_eq : (box27686_21_gram1670_left.bind (run row27686Orientation.signs 32 0x98b69675867597838573984387a185a196718621762184a082a043a761a581932173a0738073a653765395439143635287a175a195718571a4715471a37153714371)) = box27686_21_gram1671_run0 := by decide +kernel

private def box27686_21_gram1671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1671_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_21_gram1671_run32 : Option (Grid 12) := box27686_21_gram1671_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1671_run32_eq : (box27686_21_gram1671_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_21_gram1671_run32 := by decide +kernel

private theorem box27686_21_gram1671_run : box27686_21_gram1670_left.bind (run row27686Orientation.signs 33 0x98b69675867597838573984387a185a196718621762184a082a043a761a581932173a0738073a653765395439143635287a175a195718571a4715471a37153714371) = box27686_21_gram1671_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b69675867597838573984387a185a196718621762184a082a043a761a581932173a0738073a653765395439143635287a175a195718571a4715471a37153714371 box27686_21_gram1671_run0_eq (box27686_21_gram1671_run32_eq)

def box27686_21_gram1671 : Tree 12 := .close 33 0x98b69675867597838573984387a185a196718621762184a082a043a761a581932173a0738073a653765395439143635287a175a195718571a4715471a37153714371
private theorem box27686_21_gram1671_checked : box27686_21_gram1671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1670_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1671_run (by decide +kernel)

private def box27686_21_gram1672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1670_right.bind (run row27686Orientation.signs 32 0x826186b996b861758673827361732173984376929672635287a1973184a092a03270a94043a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_21_gram1672_run0 : Option (Grid 12) := box27686_21_gram1672_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1672_run0_eq : (box27686_21_gram1670_right.bind (run row27686Orientation.signs 32 0x826186b996b861758673827361732173984376929672635287a1973184a092a03270a94043a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031)) = box27686_21_gram1672_run0 := by decide +kernel

private def box27686_21_gram1672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1672_run0.bind (run row27686Orientation.signs 3 0x826186b996b8))).map Grid.toRows)
private def box27686_21_gram1672_run32 : Option (Grid 12) := box27686_21_gram1672_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1672_run32_eq : (box27686_21_gram1672_run0.bind (run row27686Orientation.signs 3 0x826186b996b8)) = box27686_21_gram1672_run32 := by decide +kernel

private theorem box27686_21_gram1672_run : box27686_21_gram1670_right.bind (run row27686Orientation.signs 35 0x826186b996b861758673827361732173984376929672635287a1973184a092a03270a94043a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031) = box27686_21_gram1672_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x826186b996b861758673827361732173984376929672635287a1973184a092a03270a94043a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031 box27686_21_gram1672_run0_eq (box27686_21_gram1672_run32_eq)

def box27686_21_gram1672 : Tree 12 := .close 35 0x826186b996b861758673827361732173984376929672635287a1973184a092a03270a94043a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031
private theorem box27686_21_gram1672_checked : box27686_21_gram1672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1670_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1672_run (by decide +kernel)

def box27686_21_gram1670 : Tree 12 := .split 21 0x63727692978387a1973192a0a9408193a2735273914390434031327043a7a983a073a072a37153717031 1 7 (-53528895305238) box27686_21_gram1671 box27686_21_gram1672
private theorem box27686_21_gram1670_checked : box27686_21_gram1670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1668_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1670_run box27686_21_gram1670_left_eq box27686_21_gram1670_right_eq box27686_21_gram1671_checked box27686_21_gram1672_checked

def box27686_21_gram1668 : Tree 12 := .split 14 0x87a1819398a0a940807391435471403143a787a3a07375a1a471a371 3 7 (83264449919583) box27686_21_gram1669 box27686_21_gram1670
private theorem box27686_21_gram1668_checked : box27686_21_gram1668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1667_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1668_run box27686_21_gram1668_left_eq box27686_21_gram1668_right_eq box27686_21_gram1669_checked box27686_21_gram1670_checked

private def box27686_21_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1667_right.bind (run row27686Orientation.signs 15 0x84a098408073507354719541403184a743a787a3a07375a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram1673_run0 : Option (Grid 12) := box27686_21_gram1673_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1673_run0_eq : (box27686_21_gram1667_right.bind (run row27686Orientation.signs 15 0x84a098408073507354719541403184a743a787a3a07375a154a1a471a371)) = box27686_21_gram1673_run0 := by decide +kernel

private theorem box27686_21_gram1673_run : box27686_21_gram1667_right.bind (run row27686Orientation.signs 15 0x84a098408073507354719541403184a743a787a3a07375a154a1a471a371) = box27686_21_gram1673_run0 :=
  box27686_21_gram1673_run0_eq

private def box27686_21_gram1673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1673_run0 0 0 3 7 (83264449919583) false).map Grid.toRows)
private def box27686_21_gram1673_left : Option (Grid 12) := box27686_21_gram1673_leftRows.map Grid.ofRows
private theorem box27686_21_gram1673_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1673_run0 0 0 3 7 (83264449919583) false = box27686_21_gram1673_left := by decide +kernel

private def box27686_21_gram1673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1673_run0 0 0 3 7 (83264449919583) true).map Grid.toRows)
private def box27686_21_gram1673_right : Option (Grid 12) := box27686_21_gram1673_rightRows.map Grid.ofRows
private theorem box27686_21_gram1673_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1673_run0 0 0 3 7 (83264449919583) true = box27686_21_gram1673_right := by decide +kernel

private def box27686_21_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1673_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675967186217621984096b861a5a621862184a0984082a761a582738073a6537653635287a19571973184a084938193a273527321738073914390436372a051503140313270984043a732a787a384938073765390436372a072a371537143717031))).map Grid.toRows)
private def box27686_21_gram1674_run0 : Option (Grid 12) := box27686_21_gram1674_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1674_run0_eq : (box27686_21_gram1673_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675967186217621984096b861a5a621862184a0984082a761a582738073a6537653635287a19571973184a084938193a273527321738073914390436372a051503140313270984043a732a787a384938073765390436372a072a371537143717031)) = box27686_21_gram1674_run0 := by decide +kernel

private def box27686_21_gram1674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1674_run0.bind (run row27686Orientation.signs 20 0x86b996b898b69675967186217621984096b861a5a621862184a0984082a761a582738073a6537653))).map Grid.toRows)
private def box27686_21_gram1674_run32 : Option (Grid 12) := box27686_21_gram1674_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1674_run32_eq : (box27686_21_gram1674_run0.bind (run row27686Orientation.signs 20 0x86b996b898b69675967186217621984096b861a5a621862184a0984082a761a582738073a6537653)) = box27686_21_gram1674_run32 := by decide +kernel

private theorem box27686_21_gram1674_run : box27686_21_gram1673_left.bind (run row27686Orientation.signs 52 0x86b996b898b69675967186217621984096b861a5a621862184a0984082a761a582738073a6537653635287a19571973184a084938193a273527321738073914390436372a051503140313270984043a732a787a384938073765390436372a072a371537143717031) = box27686_21_gram1674_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b996b898b69675967186217621984096b861a5a621862184a0984082a761a582738073a6537653635287a19571973184a084938193a273527321738073914390436372a051503140313270984043a732a787a384938073765390436372a072a371537143717031 box27686_21_gram1674_run0_eq (box27686_21_gram1674_run32_eq)

def box27686_21_gram1674 : Tree 12 := .close 52 0x86b996b898b69675967186217621984096b861a5a621862184a0984082a761a582738073a6537653635287a19571973184a084938193a273527321738073914390436372a051503140313270984043a732a787a384938073765390436372a072a371537143717031
private theorem box27686_21_gram1674_checked : box27686_21_gram1674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1673_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1674_run (by decide +kernel)

private def box27686_21_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1673_right.bind (run row27686Orientation.signs 32 0x10a3a083a173a07380a270a2a382a082826186b996b89675617586217621984061a58273a6537653635287a19571973184a0213084938193a273527380739543914390436372a051503140313270984043a732a787a38073a072a371537143717031))).map Grid.toRows)
private def box27686_21_gram1675_run0 : Option (Grid 12) := box27686_21_gram1675_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1675_run0_eq : (box27686_21_gram1673_right.bind (run row27686Orientation.signs 32 0x10a3a083a173a07380a270a2a382a082826186b996b89675617586217621984061a58273a6537653635287a19571973184a0213084938193a273527380739543914390436372a051503140313270984043a732a787a38073a072a371537143717031)) = box27686_21_gram1675_run0 := by decide +kernel

private def box27686_21_gram1675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1675_run0.bind (run row27686Orientation.signs 17 0x10a3a083a173a07380a270a2a382a082826186b996b89675617586217621984061a5))).map Grid.toRows)
private def box27686_21_gram1675_run32 : Option (Grid 12) := box27686_21_gram1675_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1675_run32_eq : (box27686_21_gram1675_run0.bind (run row27686Orientation.signs 17 0x10a3a083a173a07380a270a2a382a082826186b996b89675617586217621984061a5)) = box27686_21_gram1675_run32 := by decide +kernel

private theorem box27686_21_gram1675_run : box27686_21_gram1673_right.bind (run row27686Orientation.signs 49 0x10a3a083a173a07380a270a2a382a082826186b996b89675617586217621984061a58273a6537653635287a19571973184a0213084938193a273527380739543914390436372a051503140313270984043a732a787a38073a072a371537143717031) = box27686_21_gram1675_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x10a3a083a173a07380a270a2a382a082826186b996b89675617586217621984061a58273a6537653635287a19571973184a0213084938193a273527380739543914390436372a051503140313270984043a732a787a38073a072a371537143717031 box27686_21_gram1675_run0_eq (box27686_21_gram1675_run32_eq)

def box27686_21_gram1675 : Tree 12 := .close 49 0x10a3a083a173a07380a270a2a382a082826186b996b89675617586217621984061a58273a6537653635287a19571973184a0213084938193a273527380739543914390436372a051503140313270984043a732a787a38073a072a371537143717031
private theorem box27686_21_gram1675_checked : box27686_21_gram1675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1673_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1675_run (by decide +kernel)

def box27686_21_gram1673 : Tree 12 := .split 15 0x84a098408073507354719541403184a743a787a3a07375a154a1a471a371 3 7 (83264449919583) box27686_21_gram1674 box27686_21_gram1675
private theorem box27686_21_gram1673_checked : box27686_21_gram1673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1667_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1673_run box27686_21_gram1673_left_eq box27686_21_gram1673_right_eq box27686_21_gram1674_checked box27686_21_gram1675_checked

def box27686_21_gram1667 : Tree 12 := .split 2 0xa0727031 1 10 (127832457398717) box27686_21_gram1668 box27686_21_gram1673
private theorem box27686_21_gram1667_checked : box27686_21_gram1667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1661_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1667_run box27686_21_gram1667_left_eq box27686_21_gram1667_right_eq box27686_21_gram1668_checked box27686_21_gram1673_checked

def box27686_21_gram1661 : Tree 12 := .split 2 0x92303270 1 7 (-59244553927813) box27686_21_gram1662 box27686_21_gram1667
theorem box27686_21_gram1661_checked : box27686_21_gram1661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1647_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1661_run box27686_21_gram1661_left_eq box27686_21_gram1661_right_eq box27686_21_gram1662_checked box27686_21_gram1667_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
