module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2099

private def images : List Nat := [
  0x756d3600833c54864c04151568190f9b2caa1e20121e5b328a91e20121e550ad4600874cdd03404044a8cb29e5128c09228ebc1a5009c4b1a095cead48dd764ea6011512026aab9871a6f02026a63ac71a6b048dd564ec6011512018a9bac71a6b02022a9b2c71a6ae71ad5800456c90a40ad2800c55d5cc40a54800c55ddcc5480415a147190d5500414a167190d74c0435a145090d33840942eaa21a5302ee8090b2b6543020e9090b2b69610208b99cd2aeb334040456ec929e565004149568190f120c08524cbb9655480415e147190d202ce609493c692202cca09493be5074c04356165090d128c04524ebc1a5120c084aecab96501102a2ad06c9e701102a59506c9e712080552ce9b22770af3a00c54c58a602b6708c92ae1212292500878d98e0128a909076de0e33ad0900456d10a33ad5800456c90a34292400457d94c30102a424f2b6eb12a96400c56ca0e55a541100d820ce552571100d820ce75a153100d9204a122d2800c55d5cc00a48a114d3bed112a544100dbc0ce0399621851a2912142574180fa288c638041515691911029c4808c9ada4d41ad0900457d14c81ace900456d10a80a48b00c55d5cc91ad0400457d14c00a48800c55d5cc532961100f920d08380435a545090d01a1220949ab99683a573100da204a028c2811cdbcaa903004149548190f63af3a00833c54812a964100f6c8d000a06728974d5930120e328576c914b268c91e20129e5122d4518119b08e10246a290d2bed1a3004149568190f012cc708c95d612a32f1900833bd480304625e548214f9c6cca8d2033965a46cc98d2033965bc68c98d20339650468c98d20339652315604dd4408d053004152568190f019d0220559b1560268e98d60341a5a3af3600833c548b3a93600833c5481200654a96711910194224a16ab1c99a6cea8d60341a50104a33a176a25555a541100f6a0d014806522d571191552571100f6a0d053296110117a0d21024642acd2be911010692a8d2bef1028c29120f6d2e99a6cca1e20129e50088a71a134b2d510206aa24b2b6ef001c499a091aeada2a37980871a58e0110255190b49e7bd24a81de0121a5a5a4a81de0121a5b524a81de0121a50524a81de0121a533840856ea921a5010c262ad0aba691208054a8eb322701102a3150bc9e712080942eca29e70110253290bc9e70110292a8ebc1a7102069110b6de8f03296218517a91203996218538a91403046252568214f038462519692151a46ca91de0121a5b468a91de0121a5bc68a91de0121a5808c0ba24cab9658184093aeaa21a58cecaa1de0121a51010491a0f6d2eb0468a91de0121a5,
  0x742d5600833cd484cecca1e20129e5302f26d1e91acb100984abaf13cd2b1208055e8e9b22701102952ee5c1a7818807566ab3123202ca9b2a87c4e34bacca1e6012a258d15661e62011c91a5d582ee401a4d8d2cc98d2033965301027d1b69c4ab12154600879d9d015d12500878d18e15617400877c94c01942b118f8d269356ce800456c90a15a8a400c56ca0e546961100d920ce546971100d920ce0584a311cd9221515248800c55ddcc142d5700c54cd8a64d561100fa20d001aae9918b1a63604d962184fa291005596218517a91254e971100f6a0d000a06a91cd5dd334cecea8d60341a503a93600833c5488da8a91de0121a548dd582ee401a4d202ae9a98919e362026c8aac919df400984a99d19a6eb01102952f05b5e798d96726a401a0ba02377914919db2756173100d9204a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83960 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 1, 1, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83961 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 1, 1, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83962 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 4, 1, 0, 1, 1, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83963 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 1, 1, 0, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83964 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 1, 1, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83965 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1, 0, 1, 1, 0, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83966 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 1, 0, 5, 4, 1] 8 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83967 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 5, 4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83968 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 5, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83969 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83970 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 1, 0, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83971 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 5, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83972 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83973 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83974 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83975 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x131fd906a37806a37906a37706a37a06a37b06a37c06a37d131fda06a37206a37406a37506a37106a37306a376131fdb06a3701215c41130cd1131b510aef20f08810ead2c0e8f020d897405a33405a32a06a3d605a32905a32b05a32506a3d40c8fb405a324032b3b0b0c2f02b4f10a112d02b4f2032b3c02b4f005a33305a33506a3d905a32605a32806a3da06a3db05a32709871305a32d06a3d806a3d705a32c0081ea06a3d5088ea005a3230081e90081e807a44707a44907a44806a3d105a32005a32206a3d206a3d305a32102b4ec04a69202b4ee032b3d02b4ef02b4ed0081e50081e40081e6010c900081e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83976 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x19a0c018ad25179f1a179f1b169f4c159f0e159f0f169f4d169f4e159f10179f11179f12148184169f4b159f0d148183)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83977 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x3237383d2d123d2cf03d2cf632314e32314d32315a3c5f6f2dd2c02667672667853b5df13adf812dd2af39e6952dd2dd2dd2e12dd2d138da7238df810a112b1deb3f1dedf51ded5137dda81dedf41ded501deb391dedee36e75035cc993413013227703412f13412ee3412ef3412f03412ed33870d3227d63227d53227da312727088e9f30271d2f023d2667b32667bc2853292e48522dd29d2667b725610709871b2dd2ba2dd2ab2c5f6f28533c088ea32667e02b04ba2a2cd62a2cd5292cda292cdb292cd928530b26679b27e19526679a255ea7088e942452442160e82359812252412160e72160e520d9741dedf11ded4e1deb3e1dedf21ded4f1deb371deded1deb361dedec1ded4c1fd3041dedf31e61901deb381cdea81b8e3b1a84a4),
      (71, 0x57b6f556a79155eff1546cf85369774f2d915246bf51468b50e3ab50e3ac50e3ad50e3ae1fe79650e8c61bac654f4c984e95ff4d503a2dd2bf2de76642710d3b5d1a3adf482dd2ad4271064c0c532dd2e02dd2cd38d54c4b8f5142711042710c4af36d49d5d8426ddf479a7248e4c1479d4d479d48479d4c479d4f479d4a09871a2dd2b9464a812c5fcd28533d088ea245e6234403be2853114369f327e19440ef31255ea4088e934354fe4354fa4354f74354d942710f42710940f1f640f1f341623140f1f740f1f540f3c93f55f91cd7cb3e84b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83978 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x5146ba59ca7d50e3af50e8c75814e536e743)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83979 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83980 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (82, 0x6ec5357bd4387bd4126dc54e6c630a66e7451324ca6c630760e8226b35876c63097a6f8d5fab0579ed2d78e6dd57c00e77c38576be2f6b358675bc6274c34673bada7297227196d77196d57196d96ec53613250a7049aa704fe170506a65b2d16f4bad6ec5346c630866e7496dc54d6acffa6ac6e41325076c630660e8276b35a96ac9db69d1525fadf869cdcf6816443412f93412f73412f83227dc13250c312737322a62322a6131273931273813250964c56067673764c53813250b61631e61632166e75765b2d260e81764c53763542862464313250861632060e8285fadf95c33d05eafd55daf005c33d15c300d5b06e75a8c0b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83981 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83982 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x8751d58751e28751c4873a818539ae32315d2668a47eeda68660a37eeda38551c106a61c02b65884b6545c241d83a2c75c241e1122db820cbf820cbe820cc6820ca9820cbd820cb0820cb3810bce810bcc55e67f80e96a7f3cfa7eeda57f30cc7eeda27dc2a27dc2a17cc1d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83983 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (60, 0x9e515b9d2d358a68ca88a62a36e6bb9c615136e6ba9d2d2e9c615236e6b99bec9559a5f99acd349ace969ab1ec998afa36e6bf906fee906fe498ec4097aa1796694f922b709550b442713b90755c3f6a8f9450b09363cc8e0e28924c54910998906fcb906fcd8f4b988e0b2332373d3d2c873231612dd2068d10651dea288a6da51dea27088e5e2357ad8c5e771dea241dea251dea1f1deb741dea261deb6a8a6e4f8b597a8a6d8e89028a88a36a88a3b588a369)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83984 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83985 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x7eee867eee83a839688a6c218a6e4e7eee829d2d27a7e6ef02ac6079ed166c680ca6e207292c841dec1ba5b8b261681c6167fda4259ba394ec9e511b7f31b4a2e6d37dc37f7eee847f31b37eee857dc2a8a1dfe8906fcc36e6bd7f31b17f31b2a1dfeaa0f2ea36e6bc9f43289f43299f43277dc32f7dc334)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83986 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83987 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83988 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83989 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83990 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83991 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83992 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83993 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83994 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83995 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83996 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83997 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83998 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83999 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 2, 0, 5, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2099
