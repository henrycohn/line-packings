module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2590

private def images : List Nat := [
  0x12acc200d2441d5a9d519d9834b880122ce300925519133a081009665152202365326675523232d0300545490f201f7a2a2664d23adc8033a6d58d3112a6c200d4441d79b0c023ab148d77122ae3009255991b304022a8989df233a48100966455448dd7acd878a880201f455a2664d23201358398255a6720133732c25522733902011536469712ace200d444a0d012f25090c33a15bc08033aad58d339a40465a233be8a12aae200d644a0dab8c0242f348d6dab40244ae579e2a33a881009664d51341440091595daf121c401a12b55abab40685a6558d2ebc8698d18a200ce12ad030092651c9651020115389df785c801224b69df4b548033a6d58d31121c401a12bb6ab34144009179368fbc40464d271aeaea5cc023a7148d6d12ab030092659c9b4c4022a8989ded14184019d2b556914184019d2baea903a4811a0cb5565348801228bbb5f105a6c22a28a3ce3052061224ab3da5049c61220aa5da5b01b2408c47560b0590233aac8cd650590233a6ca456550a6c200c8859d550a6c200c885dd5012ae3090a95a0d012f03090aa3e4d012ae3090a95e0d15c8033a6daad3104c4675aa9595b098aac200c8859cb0548a95ded38d3103c4895ea7695701c931bd18a200ce00a6c200c8851cb05902342b3595af15480332cb9a62f34c4022a898beed1da299d18e3008a05cc2442af69573a01b2408c475a0ba0a6c200c8859cb12c06756654c6cc3340244ae57c68a001b2408c47560b150c0232cf8a66b00a6c200c8855cb04c4022a8989ded01236a29e8934e31a5969d5c55c0c03310201157ace2f7c8f1bd1481008c3310201155b4e2f1add54de056c8c03394201195b4d311a593addc55c0c0129c601192a5e2981a481008e65954bb4068566558d2e0120812a4ca5de7848801228b69df63218400952a3ed1754402326b49e363394201197aa67140af03008a64dd5719440091093697340801224bab6ef00a76619c88556564c04755271aef040ab03008a659d3129c601194b46699340685ea558d2e81a881008e64d56b440464d271aeae101b241a0475aab658c023a7148d7500aae3220a95da593402452e579e2a33102011559c6cfac0efbc9481008c3310201153b468f3208012a4dabef1619440090e8565790aee300885459503902342ec9d56503902342acb4d65b8a6e300885519150984019c885eb3b0a6e300885519150984019c8856d37b40695ea558d3041a8a100907599385c8033aad58d331cdd74d5878a8809408033aed58d358cc04655271aeee102345118675a6941aca100907559364c4022ac989df480aae30088559937304022ac999e34,
  0x12a6e30088a59916d40685e6558d2e122ae200ca95a0d33af240810a308a8a40465a671aeae122ae200ca95e0d3428a2004eb490d6dc0693ea558d30b4d02019cca456512aaf91808b30909a404646e71aeaebccc023ab148d6d12a7781808a308e142ac200c8959cb14aee200c8a360b142ac200c895dcb332c810090755533328810090759536d40244ae579e2a50af461012440cebd48033a6d58d319dc4022a8989ded012f37184c55110012b67184c5491005608119ccb4d6535c801228b6be3365c4022a8989df235c801224bab5f1359020114cace2f055c61220a95da5354801224b6bef1359020114c9c68f358801220b9b6afb82758204a230ce0550233aec8cd65a01b79204a238d00562a2326675d2304d4465a3548cef88ab66100a448ce782b79204a230d00544674ee9595b0a8af16100a448ce03c8aa5e2d38d33b82af9204a230d0002af9204a230d005502342f3595af15c803328b9a62f35c4022a498bead0458455a6f38d35a0a766100a440ceb8a746100a440cea82768204a230ce14c0672ea54c6cc98ab66100a440ce15cc02328f8a66b00a746100a440ce002758204a230cea02ef9204a230d03414400915bb64f902b78204a230ce12ace3009095189332881009674d5133248100967515150af161014448ce638699daa0341651228c3009693d511228c300968494f12ace30092451918540244ae569dea012f1618545490e01276618545410e012f4618525410eacc0675a2558d2c00af36114e341148bc04552e33b64850a7661014440ce9d402442e569dea1228a200d075993122cc200d282dd5012f2408cc7560b122ca200d075593012b2408cc75a0b012f0408ca64dd5012b0408ca659d32023465a6672d2348dd59d9878a8802022a65a667552395df4408103308a856f24080e3308a33944009158365712184019d285d750124811a0c75aab65a8a2004e34112]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x1ecd141fe8a61c29e81ecd171d56551c29ee1bcd131bcd1018462b1ad40219e88e18462c0229f60229df17bc5b16181c15455e12939414160513e6dc1293c401b21f11ba9b01b21401b21b01b21501b21c01b22001b28801b28d01b28f11ba9901b21801b21901b28b01b21001b21101b28601b27d01b27e01b21d01b28e01b27b01b27c01b28001b27f01b23511ba9d01b22d01b23001b22e01b23101b23601b29901b29b01b29d01b23201b23301b29c10a37c0fa22a0d1fe10ea0cf0ea0d10d1ff00ea0e50d1fe80ea0ce0ea0d00ea0e40d1fdb0d1fd80b1fc80ca0ca0ca0cb0b1fd60ca0e20b1fd004506d01aa950a60fb04506c01aa94096853084d350738e00651d904506f01aa8405d1ce04507001aa850368e40226b301aa99004357),
      (96, 0x1293a5084b521bcd36338fa334880020dd2720dd251c29c62566371fe8371c29c71d58b31d58ac1c29cf1bcd111bcd0a2fdd142fdde70229e717bc5c338fa1338f99338f8c1d548b1d548a1d5eec1d5eeb2d91581c24b1321e1d31525a129381301bd61fe83812939b2fe05f2fe0892e633f1fe8392d91572b24af1ed1301d5e8c1c24b02cc94f1fe8a72b24982a52b22a52b11846311ad3fd29759618462f161d0a24e97012937f289a6b1bcdac289d341bcdaa1bcd9f1bcd9a1bcd6f1bcd6c1bcd5520dd4320dd4123ae2a1c29e927e4592664f90369f725652324e97223ae501c29ea161a5424e971129390021a65021a4817bf9225652824e96923ae6a1c29ef2298ef13e2bc1293ad1bcd39084d381bcd352107ef1ecd1120dd141c29e7),
      (18, 0x12936d289d371bcdab1bcda01bcd9b1bcd6d1bcd5623ae271c29c82664fb0369ac23ae4d1c29c9129387021a4c17bf9323ae691c29d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x3cbce63cbcef3cbce93cbcee4827b03b26d23b26d33b26ce3b26cf3b26d13b26d03cbd7d3b26ee3cbd8a3b26ef3cbd823b26ec3cbd893b26f03cbd813b26ed4796e7462a1145923d441ad33b26c34318d636022c42022b3cbce341ad58418f3d4008fa3f26653e990a3b26d43d143037a0843cbd7c3b26f33cbd883b26f43cbd803b26f23a0de139bbb5388334378dcb360231360232350224)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x4909044b09024a0cfb49090c49090d49090b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x161a6c5c9a6f021a67021a4a4c4b8f2298f01bcb511bcb531bcb525f965e2898245e49571bcb454c4b524c4b534c4b515ca9e11bcb3b4c4b395ca9f85d68914c4b3b5caa070229f80229e15bcb211bcb245ae88659d2ac58267c17bace16182414165e55b19b572ca6289a691bcb921bcb7f564db2021a6a1bcb5455af5155af520229fd4c28e950be524c28e24c28f04c28e44c28f14c28ea021a5a4c28ef549bc650be514c28c14c28c24c28c04c28a14c28a34c28a0539e3b4c28ac4d28b74d28b6539e2b4d28a9521c985114724c297850be504c294c4c29864c294e4c29874c2979021a524c298522938e4c290c4c290d4c290b4f9f194e9ec74c4bd84c2a324d4bd54d2a2f084d36073a994c4bf14c2a4e4c4bf34c2a500226b40226ab),
      (27, 0x4c4b452cc957663ace2a52ac4c4b2465a67c6468864d4b216352a861d2a96275c361d2a8161d356018f0289a6c1bcb8f1bcb91289d351bcb905c9a4a1bcb7d4c4b7b4c4b905c9a6727e5004c4b7d4c4b91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (71, 0x8098b47f46866352d67dc6a77f46877ef4217dc6a67311e17b3e887117857c11b87b3e877117846352da6fcd8a6fcdba6352d86352d770dd606fcd886fcdb86d54e57a75d76b4d9b6b4d9a5f965479151878498b78498a6b51476b51467747336a657875c6c077473476e96175c6c17425ce7425cd17bad573151c73151d73153372298e71161770dcd46fccea69555e6a657370de476fcede69555f68f3d258267758267658265267bac267bac16e15d16352d36352d26d54cd6cf5c96b51456b514469555b6a655869555c68f3d167babe67babd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x731eb87c1e984914784b14776018e67232478395168395958395d2722fb84a1c9c4920944920957da08d49148049148149147f7b33fb822f0b7b4f4a81cd2b722fd9722fc40229dd7b4e217b4e1f17bad2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 8 190 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (62, 0x8c07bf8f07bb8bace88b8ea98bace78b8ea88e0fa35f965f8db0d28d90778c0a008c0a018c0a068bace58b8ea48bace68b8ea558267a8b8ea78989288989278a8baa89891f898920898929871068880e818710a7880e6687109c871053880e6587109b871052871022871008871006710a34710a32710a2f710b928610bc870f92870f8c710b9186106f80a4ae80a497851bd0851bcb851bcc851bcd851bce851bd3841395841396841398851bd5851bd784139a851bda8413c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 6, 7, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 3, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 3, 0, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 0, 0, 6, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 0, 6, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 6, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x9706429706419605bf9605c09605c19505b594458d93cbcb92185e921857914bc7909191)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x9a875a9a87599b8c1f9a875c9a875d9a875e94458e99b0e099ce4a99b0df921866921865914bcf912a299891c59891c697064e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (28, 0xa39bffa39bf09215d1921592921511a29667a193a69215a892153ba09ef49893729f21df9e218c9d36989d36d49d36979d36d35f95e09218ab9c191e912a2498936592189c9218b8912a12912a239091949891cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xb63727b63730b6372eb63731b6372fc03671c218a1b59ae2c19849b63726b6372cb6372db59ae1b6372ab6372bb59ae0c03021b59ad5b19adabf132ebea17fab2728ab272aab272bab272cab272dbd267bbb92ebbb92ecbc9193ab272eab272fbb92eaba9f4da992dfa39d98a39b2ca39d97a39b2bb9bd8dab273eb9bd8eb81e33b9bd8fb81e35a196a4a19334b6371db6371eb59addb6371cb59ad4b73718b63722b59ad0b59adcb59adbb59ad3b63720b63724b63721b63725b59adeb59adfb6371fb63723b59ad6b59ad7b496f2b3376bb292b1b19aecb08143b08142a72a5bab2718af8f46ae085aad244eac9a19a72a5c3d14baa992fcab2719aa2716ab271aaa2717a992e9a992e8a80deba727cea50238a68db7a50239a5023aa480d3),
      (12, 0xc496c5c493595f98b4b9bd00b9bd02b9bd04a1967fb9bd01c49465c49468c4946cc3b458)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 4 8 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xc60b78c60b77c50917c50918c50919c508b1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xda689c9d512ad93ab7d8cb44914b20d6a657d8cb23914b22d6a659d7689e914b23d6a658c72659c72657d56104d3e105d4f58ad3e104c84b4fc84b50d2d12ad2d12bd1e89cd0d333c7264ac7264dcd3050cf3043ce441fcd3070cd3071c72656a39c6ba39c5fa39c69a39c6aa39c5da39c5e9128b55f95b89128619128a89128be9128bfa193f99128689128aa9128699128aba193f6a193f7a39c68a39c5c9128f69128f79128f8a193f5cc3475cb34629d371b9d37429d371a9d37415f95a5912a5a912a69912a6ac225aa912a5d912a67912a5e912a68c7266dc9273a9d517d9d37569d517c9d3755914bf9912a6e914bfa912a6fcababac927419d51759d37109d51749d370fc84b8c912a2e914bd6912a30914bd7912a31c7265bc7265a),
      (10, 0xdccb50dccb4f914b43d8cb20914b44cabab7d6a64ddb53339d512bd6a64a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 6, 7, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 4, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 4, 0, 0, 6, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 4, 0, 0, 6, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 4, 0, 0, 6, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 0, 0, 6, 7, 7, 6, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2590
