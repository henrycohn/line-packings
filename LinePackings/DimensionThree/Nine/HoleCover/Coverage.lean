module

public import LinePackings.DimensionThree.Nine.HoleCover.Data
public import LinePackings.Geometry.Spherical.ProjectiveCubeParts
import Mathlib.Tactic.FinCases
import LinePackings.DimensionThree.Nine.HoleCover.Block00
import LinePackings.DimensionThree.Nine.HoleCover.Block01
import LinePackings.DimensionThree.Nine.HoleCover.Block02
import LinePackings.DimensionThree.Nine.HoleCover.Block03
import LinePackings.DimensionThree.Nine.HoleCover.Block04
import LinePackings.DimensionThree.Nine.HoleCover.Block05
import LinePackings.DimensionThree.Nine.HoleCover.Block06
import LinePackings.DimensionThree.Nine.HoleCover.Block07
import LinePackings.DimensionThree.Nine.HoleCover.Block08
import LinePackings.DimensionThree.Nine.HoleCover.Block09
import LinePackings.DimensionThree.Nine.HoleCover.Block10
import LinePackings.DimensionThree.Nine.HoleCover.Block11
import LinePackings.DimensionThree.Nine.HoleCover.Block12
import LinePackings.DimensionThree.Nine.HoleCover.Block13
import LinePackings.DimensionThree.Nine.HoleCover.Block14
import LinePackings.DimensionThree.Nine.HoleCover.Block15
import LinePackings.DimensionThree.Nine.HoleCover.Block16
import LinePackings.DimensionThree.Nine.HoleCover.Block17
import LinePackings.DimensionThree.Nine.HoleCover.Block18
import LinePackings.DimensionThree.Nine.HoleCover.Block19
import LinePackings.DimensionThree.Nine.HoleCover.Block20
import LinePackings.DimensionThree.Nine.HoleCover.Block21
import LinePackings.DimensionThree.Nine.HoleCover.Block22
import LinePackings.DimensionThree.Nine.HoleCover.Block23
import LinePackings.DimensionThree.Nine.HoleCover.Block24
import LinePackings.DimensionThree.Nine.HoleCover.Block25
import LinePackings.DimensionThree.Nine.HoleCover.Block26
import LinePackings.DimensionThree.Nine.HoleCover.Block27
import LinePackings.DimensionThree.Nine.HoleCover.Block28
import LinePackings.DimensionThree.Nine.HoleCover.Block29
import LinePackings.DimensionThree.Nine.HoleCover.Block30
import LinePackings.DimensionThree.Nine.HoleCover.Block31
import LinePackings.DimensionThree.Nine.HoleCover.Block32
import LinePackings.DimensionThree.Nine.HoleCover.Block33
import LinePackings.DimensionThree.Nine.HoleCover.Block34
import LinePackings.DimensionThree.Nine.HoleCover.Block35
import LinePackings.DimensionThree.Nine.HoleCover.Block36
import LinePackings.DimensionThree.Nine.HoleCover.Block37
import LinePackings.DimensionThree.Nine.HoleCover.Block38
import LinePackings.DimensionThree.Nine.HoleCover.Block39
import LinePackings.DimensionThree.Nine.HoleCover.Block40
import LinePackings.DimensionThree.Nine.HoleCover.Block41
import LinePackings.DimensionThree.Nine.HoleCover.Block42
import LinePackings.DimensionThree.Nine.HoleCover.Block43
import LinePackings.DimensionThree.Nine.HoleCover.Block44
import LinePackings.DimensionThree.Nine.HoleCover.Block45
import LinePackings.DimensionThree.Nine.HoleCover.Block46
import LinePackings.DimensionThree.Nine.HoleCover.Block47
import LinePackings.DimensionThree.Nine.HoleCover.Block48
import LinePackings.DimensionThree.Nine.HoleCover.Block49
import LinePackings.DimensionThree.Nine.HoleCover.Block50
import LinePackings.DimensionThree.Nine.HoleCover.Block51
import LinePackings.DimensionThree.Nine.HoleCover.Block52
import LinePackings.DimensionThree.Nine.HoleCover.Block53
import LinePackings.DimensionThree.Nine.HoleCover.Block54
import LinePackings.DimensionThree.Nine.HoleCover.Block55
import LinePackings.DimensionThree.Nine.HoleCover.Block56
import LinePackings.DimensionThree.Nine.HoleCover.Block57
import LinePackings.DimensionThree.Nine.HoleCover.Block58
import LinePackings.DimensionThree.Nine.HoleCover.Block59

/-! # Exhausting all pairs of projective charts -/

public section
namespace LinePackings.NineHoleCover
open ProjectiveCube

private def groups : Array (PartGroup table) := #[
  Block00.group0,
  Block00.group1,
  Block00.group2,
  Block00.group3,
  Block01.group4,
  Block01.group5,
  Block01.group6,
  Block01.group7,
  Block02.group8,
  Block02.group9,
  Block02.group10,
  Block02.group11,
  Block03.group12,
  Block03.group13,
  Block03.group14,
  Block03.group15,
  Block04.group16,
  Block04.group17,
  Block04.group18,
  Block04.group19,
  Block05.group20,
  Block05.group21,
  Block05.group22,
  Block05.group23,
  Block06.group24,
  Block06.group25,
  Block06.group26,
  Block06.group27,
  Block07.group28,
  Block07.group29,
  Block07.group30,
  Block07.group31,
  Block08.group32,
  Block08.group33,
  Block08.group34,
  Block08.group35,
  Block09.group36,
  Block09.group37,
  Block09.group38,
  Block09.group39,
  Block10.group40,
  Block10.group41,
  Block10.group42,
  Block10.group43,
  Block11.group44,
  Block11.group45,
  Block11.group46,
  Block11.group47,
  Block12.group48,
  Block12.group49,
  Block12.group50,
  Block12.group51,
  Block13.group52,
  Block13.group53,
  Block13.group54,
  Block13.group55,
  Block14.group56,
  Block14.group57,
  Block14.group58,
  Block14.group59,
  Block15.group60,
  Block15.group61,
  Block15.group62,
  Block15.group63,
  Block16.group64,
  Block16.group65,
  Block16.group66,
  Block16.group67,
  Block17.group68,
  Block17.group69,
  Block17.group70,
  Block17.group71,
  Block18.group72,
  Block18.group73,
  Block18.group74,
  Block18.group75,
  Block19.group76,
  Block19.group77,
  Block19.group78,
  Block19.group79,
  Block20.group80,
  Block20.group81,
  Block20.group82,
  Block20.group83,
  Block21.group84,
  Block21.group85,
  Block21.group86,
  Block21.group87,
  Block22.group88,
  Block22.group89,
  Block22.group90,
  Block22.group91,
  Block23.group92,
  Block23.group93,
  Block23.group94,
  Block23.group95,
  Block24.group96,
  Block24.group97,
  Block24.group98,
  Block24.group99,
  Block25.group100,
  Block25.group101,
  Block25.group102,
  Block25.group103,
  Block26.group104,
  Block26.group105,
  Block26.group106,
  Block26.group107,
  Block27.group108,
  Block27.group109,
  Block27.group110,
  Block27.group111,
  Block28.group112,
  Block28.group113,
  Block28.group114,
  Block28.group115,
  Block29.group116,
  Block29.group117,
  Block29.group118,
  Block29.group119,
  Block30.group120,
  Block30.group121,
  Block30.group122,
  Block30.group123,
  Block31.group124,
  Block31.group125,
  Block31.group126,
  Block31.group127,
  Block32.group128,
  Block32.group129,
  Block32.group130,
  Block32.group131,
  Block33.group132,
  Block33.group133,
  Block33.group134,
  Block33.group135,
  Block34.group136,
  Block34.group137,
  Block34.group138,
  Block34.group139,
  Block35.group140,
  Block35.group141,
  Block35.group142,
  Block35.group143,
  Block36.group144,
  Block36.group145,
  Block36.group146,
  Block36.group147,
  Block37.group148,
  Block37.group149,
  Block37.group150,
  Block37.group151,
  Block38.group152,
  Block38.group153,
  Block38.group154,
  Block38.group155,
  Block39.group156,
  Block39.group157,
  Block39.group158,
  Block39.group159,
  Block40.group160,
  Block40.group161,
  Block40.group162,
  Block40.group163,
  Block41.group164,
  Block41.group165,
  Block41.group166,
  Block41.group167,
  Block42.group168,
  Block42.group169,
  Block42.group170,
  Block42.group171,
  Block43.group172,
  Block43.group173,
  Block43.group174,
  Block43.group175,
  Block44.group176,
  Block44.group177,
  Block44.group178,
  Block44.group179,
  Block45.group180,
  Block45.group181,
  Block45.group182,
  Block45.group183,
  Block46.group184,
  Block46.group185,
  Block46.group186,
  Block46.group187,
  Block47.group188,
  Block47.group189,
  Block47.group190,
  Block47.group191,
  Block48.group192,
  Block48.group193,
  Block48.group194,
  Block48.group195,
  Block49.group196,
  Block49.group197,
  Block49.group198,
  Block49.group199,
  Block50.group200,
  Block50.group201,
  Block50.group202,
  Block50.group203,
  Block51.group204,
  Block51.group205,
  Block51.group206,
  Block51.group207,
  Block52.group208,
  Block52.group209,
  Block52.group210,
  Block52.group211,
  Block53.group212,
  Block53.group213,
  Block53.group214,
  Block53.group215,
  Block54.group216,
  Block54.group217,
  Block54.group218,
  Block54.group219,
  Block55.group220,
  Block55.group221,
  Block55.group222,
  Block55.group223,
  Block56.group224,
  Block56.group225,
  Block56.group226,
  Block56.group227,
  Block57.group228,
  Block57.group229,
  Block57.group230,
  Block57.group231,
  Block58.group232,
  Block58.group233,
  Block58.group234,
  Block58.group235,
  Block59.group236,
  Block59.group237,
  Block59.group238]

private def layout00 : Layout := (.split (.cut 0) (.cut 1))

set_option maxRecDepth 32000 in
private theorem root00 : table.Covers (root 0) (root 0) :=
  layout00.covers (groups := groups) (by decide +kernel)

private def layout01 : Layout := (.split (.cut 2) (.split (.split (.split (.split (.cut 3) (.split (.split (.cut 4) (.split (.split (.split (.split (.cut 5) (.split (.cut 6) (.split (.cut 7) (.split (.cut 8) (.split (.cut 9) (.split (.split (.cut 10) (.split (.split (.cut 11) (.cut 12)) (.cut 13))) (.cut 14))))))) (.cut 15)) (.split (.split (.cut 16) (.split (.split (.split (.cut 17) (.split (.cut 18) (.split (.cut 19) (.cut 20)))) (.cut 21)) (.split (.split (.split (.cut 22) (.split (.split (.split (.cut 23) (.split (.split (.cut 24) (.cut 25)) (.cut 26))) (.cut 27)) (.split (.cut 28) (.cut 29)))) (.split (.cut 30) (.split (.split (.split (.split (.split (.cut 31) (.split (.split (.split (.cut 32) (.cut 33)) (.split (.cut 34) (.split (.split (.split (.cut 35) (.split (.split (.cut 36) (.split (.split (.cut 37) (.split (.split (.cut 38) (.split (.cut 39) (.cut 40))) (.cut 41))) (.cut 42))) (.cut 43))) (.cut 44)) (.split (.split (.split (.cut 45) (.cut 46)) (.split (.split (.split (.split (.split (.cut 47) (.cut 48)) (.split (.split (.split (.split (.split (.cut 49) (.split (.split (.cut 50) (.split (.cut 51) (.split (.cut 52) (.cut 53)))) (.cut 54))) (.split (.cut 55) (.split (.split (.cut 56) (.split (.split (.split (.split (.cut 57) (.split (.cut 58) (.cut 59))) (.split (.cut 60) (.split (.split (.cut 61) (.split (.split (.split (.cut 62) (.split (.cut 63) (.split (.split (.split (.cut 64) (.split (.split (.cut 65) (.split (.cut 66) (.cut 67))) (.split (.cut 68) (.cut 69)))) (.split (.cut 70) (.cut 71))) (.split (.split (.cut 72) (.split (.cut 73) (.split (.split (.cut 74) (.cut 75)) (.cut 76)))) (.cut 77))))) (.split (.cut 78) (.cut 79))) (.cut 80))) (.split (.cut 81) (.split (.split (.split (.split (.cut 82) (.split (.split (.split (.split (.split (.cut 83) (.split (.cut 84) (.split (.cut 85) (.cut 86)))) (.split (.cut 87) (.split (.cut 88) (.cut 89)))) (.cut 90)) (.split (.split (.split (.cut 91) (.split (.split (.cut 92) (.cut 93)) (.cut 94))) (.cut 95)) (.split (.cut 96) (.cut 97)))) (.split (.split (.split (.cut 98) (.split (.split (.split (.split (.cut 99) (.cut 100)) (.cut 101)) (.split (.cut 102) (.cut 103))) (.cut 104))) (.cut 105)) (.split (.cut 106) (.cut 107))))) (.cut 108)) (.split (.split (.cut 109) (.split (.split (.split (.cut 110) (.cut 111)) (.cut 112)) (.cut 113))) (.split (.cut 114) (.split (.cut 115) (.cut 116))))) (.cut 117)))))) (.split (.cut 118) (.split (.cut 119) (.split (.split (.split (.cut 120) (.split (.split (.cut 121) (.cut 122)) (.cut 123))) (.cut 124)) (.split (.split (.cut 125) (.split (.cut 126) (.cut 127))) (.cut 128)))))) (.cut 129))) (.split (.cut 130) (.split (.split (.cut 131) (.split (.split (.cut 132) (.cut 133)) (.cut 134))) (.cut 135)))))) (.split (.split (.cut 136) (.split (.split (.split (.cut 137) (.split (.split (.cut 138) (.cut 139)) (.cut 140))) (.cut 141)) (.cut 142))) (.split (.cut 143) (.split (.split (.split (.split (.split (.cut 144) (.split (.split (.cut 145) (.split (.cut 146) (.split (.split (.cut 147) (.cut 148)) (.cut 149)))) (.cut 150))) (.cut 151)) (.split (.split (.cut 152) (.split (.cut 153) (.cut 154))) (.cut 155))) (.split (.cut 156) (.cut 157))) (.split (.split (.cut 158) (.cut 159)) (.cut 160)))))) (.cut 161)) (.split (.split (.cut 162) (.cut 163)) (.split (.cut 164) (.cut 165))))) (.split (.cut 166) (.split (.split (.split (.cut 167) (.cut 168)) (.cut 169)) (.cut 170)))) (.cut 171)) (.cut 172))) (.split (.cut 173) (.cut 174)))))) (.split (.cut 175) (.cut 176)))) (.cut 177)) (.split (.split (.cut 178) (.split (.split (.split (.cut 179) (.split (.split (.split (.split (.split (.cut 180) (.split (.cut 181) (.cut 182))) (.cut 183)) (.cut 184)) (.split (.cut 185) (.cut 186))) (.split (.split (.split (.split (.split (.split (.split (.cut 187) (.cut 188)) (.cut 189)) (.split (.split (.split (.split (.split (.split (.cut 190) (.split (.cut 191) (.cut 192))) (.cut 193)) (.cut 194)) (.cut 195)) (.cut 196)) (.cut 197))) (.cut 198)) (.cut 199)) (.cut 200)) (.split (.split (.split (.split (.split (.cut 201) (.cut 202)) (.cut 203)) (.cut 204)) (.cut 205)) (.cut 206))))) (.cut 207)) (.split (.split (.cut 208) (.split (.cut 209) (.cut 210))) (.split (.cut 211) (.split (.cut 212) (.cut 213)))))) (.cut 214))) (.split (.cut 215) (.split (.split (.cut 216) (.split (.cut 217) (.cut 218))) (.cut 219)))) (.split (.split (.split (.split (.split (.split (.cut 220) (.split (.cut 221) (.split (.split (.cut 222) (.cut 223)) (.cut 224)))) (.cut 225)) (.cut 226)) (.split (.split (.cut 227) (.cut 228)) (.cut 229))) (.split (.split (.split (.cut 230) (.cut 231)) (.cut 232)) (.split (.cut 233) (.cut 234)))) (.cut 235))))) (.split (.cut 236) (.split (.cut 237) (.split (.cut 238) (.cut 239))))))) (.split (.cut 240) (.split (.split (.cut 241) (.split (.cut 242) (.split (.cut 243) (.cut 244)))) (.split (.split (.split (.cut 245) (.split (.split (.cut 246) (.split (.split (.split (.cut 247) (.split (.cut 248) (.cut 249))) (.cut 250)) (.cut 251))) (.cut 252))) (.cut 253)) (.split (.split (.cut 254) (.split (.split (.split (.cut 255) (.split (.cut 256) (.cut 257))) (.cut 258)) (.cut 259))) (.split (.cut 260) (.split (.split (.cut 261) (.split (.cut 262) (.split (.split (.cut 263) (.cut 264)) (.cut 265)))) (.cut 266))))))))) (.split (.cut 267) (.split (.split (.cut 268) (.split (.split (.split (.cut 269) (.cut 270)) (.cut 271)) (.cut 272))) (.cut 273))))) (.split (.cut 274) (.split (.split (.cut 275) (.cut 276)) (.cut 277))))) (.cut 278)) (.split (.split (.cut 279) (.split (.split (.split (.split (.cut 280) (.split (.cut 281) (.cut 282))) (.split (.split (.split (.split (.split (.cut 283) (.split (.cut 284) (.split (.split (.cut 285) (.cut 286)) (.cut 287)))) (.cut 288)) (.cut 289)) (.cut 290)) (.split (.split (.split (.split (.split (.split (.split (.cut 291) (.split (.split (.cut 292) (.split (.cut 293) (.split (.cut 294) (.split (.cut 295) (.split (.cut 296) (.cut 297)))))) (.split (.cut 298) (.cut 299)))) (.cut 300)) (.split (.split (.split (.split (.cut 301) (.cut 302)) (.cut 303)) (.split (.split (.split (.split (.cut 304) (.cut 305)) (.split (.cut 306) (.split (.split (.split (.split (.cut 307) (.split (.cut 308) (.split (.cut 309) (.cut 310)))) (.cut 311)) (.split (.split (.cut 312) (.split (.split (.split (.split (.cut 313) (.split (.cut 314) (.split (.cut 315) (.split (.cut 316) (.split (.cut 317) (.cut 318)))))) (.cut 319)) (.split (.split (.cut 320) (.split (.split (.split (.cut 321) (.split (.cut 322) (.split (.cut 323) (.split (.cut 324) (.split (.cut 325) (.split (.cut 326) (.split (.cut 327) (.cut 328)))))))) (.split (.cut 329) (.split (.cut 330) (.split (.split (.split (.cut 331) (.split (.cut 332) (.split (.cut 333) (.split (.cut 334) (.split (.split (.cut 335) (.split (.cut 336) (.split (.cut 337) (.split (.cut 338) (.split (.split (.cut 339) (.split (.cut 340) (.cut 341))) (.cut 342)))))) (.cut 343)))))) (.split (.cut 344) (.split (.cut 345) (.split (.cut 346) (.split (.split (.split (.split (.cut 347) (.split (.cut 348) (.cut 349))) (.split (.cut 350) (.split (.split (.cut 351) (.split (.split (.split (.split (.cut 352) (.split (.cut 353) (.cut 354))) (.split (.cut 355) (.split (.cut 356) (.split (.split (.cut 357) (.split (.cut 358) (.split (.split (.cut 359) (.cut 360)) (.split (.cut 361) (.split (.split (.cut 362) (.cut 363)) (.cut 364)))))) (.split (.split (.cut 365) (.split (.cut 366) (.cut 367))) (.cut 368)))))) (.split (.cut 369) (.cut 370))) (.cut 371))) (.split (.cut 372) (.split (.split (.split (.split (.cut 373) (.split (.cut 374) (.split (.split (.split (.cut 375) (.split (.split (.cut 376) (.cut 377)) (.split (.cut 378) (.cut 379)))) (.cut 380)) (.cut 381)))) (.cut 382)) (.cut 383)) (.cut 384)))))) (.split (.cut 385) (.split (.cut 386) (.split (.split (.split (.split (.split (.cut 387) (.cut 388)) (.cut 389)) (.cut 390)) (.cut 391)) (.cut 392))))) (.cut 393)))))) (.split (.split (.cut 394) (.split (.cut 395) (.split (.split (.split (.cut 396) (.cut 397)) (.split (.split (.cut 398) (.cut 399)) (.cut 400))) (.cut 401)))) (.split (.cut 402) (.split (.cut 403) (.split (.split (.cut 404) (.cut 405)) (.cut 406))))))))) (.split (.split (.cut 407) (.split (.cut 408) (.cut 409))) (.cut 410)))) (.cut 411))) (.cut 412))) (.cut 413))) (.cut 414)))) (.split (.cut 415) (.split (.cut 416) (.split (.split (.split (.split (.cut 417) (.split (.cut 418) (.cut 419))) (.cut 420)) (.cut 421)) (.cut 422))))) (.cut 423))) (.cut 424))) (.cut 425)) (.split (.split (.split (.split (.split (.split (.cut 426) (.split (.cut 427) (.split (.split (.cut 428) (.cut 429)) (.cut 430)))) (.cut 431)) (.cut 432)) (.cut 433)) (.split (.split (.split (.split (.split (.cut 434) (.split (.split (.split (.cut 435) (.split (.split (.split (.cut 436) (.cut 437)) (.cut 438)) (.cut 439))) (.cut 440)) (.cut 441))) (.cut 442)) (.cut 443)) (.cut 444)) (.cut 445))) (.cut 446))) (.cut 447)) (.split (.split (.cut 448) (.cut 449)) (.cut 450))))) (.cut 451)) (.cut 452))) (.cut 453))) (.cut 454)))

set_option maxRecDepth 32000 in
private theorem root01 : table.Covers (root 0) (root 1) :=
  layout01.covers (groups := groups) (by decide +kernel)

private def layout02 : Layout := (.split (.cut 455) (.split (.split (.split (.split (.cut 456) (.split (.split (.cut 457) (.split (.split (.cut 458) (.split (.cut 459) (.split (.cut 460) (.split (.split (.cut 461) (.cut 462)) (.cut 463))))) (.cut 464))) (.cut 465))) (.cut 466)) (.cut 467)) (.cut 468)))

set_option maxRecDepth 32000 in
private theorem root02 : table.Covers (root 0) (root 2) :=
  layout02.covers (groups := groups) (by decide +kernel)

private def layout11 : Layout := (.split (.split (.split (.cut 469) (.split (.split (.cut 470) (.split (.split (.cut 471) (.split (.split (.cut 472) (.split (.cut 473) (.cut 474))) (.split (.cut 475) (.split (.split (.split (.cut 476) (.cut 477)) (.split (.split (.cut 478) (.split (.split (.cut 479) (.cut 480)) (.split (.cut 481) (.split (.split (.cut 482) (.cut 483)) (.split (.cut 484) (.split (.split (.cut 485) (.cut 486)) (.split (.cut 487) (.split (.split (.cut 488) (.cut 489)) (.cut 490))))))))) (.cut 491))) (.split (.cut 492) (.split (.split (.cut 493) (.split (.split (.cut 494) (.split (.split (.split (.split (.cut 495) (.split (.cut 496) (.cut 497))) (.split (.cut 498) (.split (.cut 499) (.split (.cut 500) (.split (.split (.cut 501) (.split (.cut 502) (.cut 503))) (.split (.cut 504) (.cut 505))))))) (.cut 506)) (.split (.split (.split (.cut 507) (.split (.split (.cut 508) (.split (.cut 509) (.split (.split (.cut 510) (.cut 511)) (.cut 512)))) (.cut 513))) (.split (.split (.split (.cut 514) (.split (.cut 515) (.cut 516))) (.cut 517)) (.split (.split (.cut 518) (.split (.split (.split (.split (.split (.cut 519) (.split (.split (.cut 520) (.split (.split (.cut 521) (.split (.cut 522) (.split (.cut 523) (.split (.cut 524) (.split (.cut 525) (.split (.cut 526) (.split (.cut 527) (.cut 528)))))))) (.cut 529))) (.split (.split (.cut 530) (.cut 531)) (.split (.split (.cut 532) (.split (.split (.cut 533) (.split (.cut 534) (.split (.cut 535) (.split (.split (.cut 536) (.split (.cut 537) (.split (.cut 538) (.split (.split (.cut 539) (.cut 540)) (.cut 541))))) (.cut 542))))) (.cut 543))) (.split (.split (.split (.cut 544) (.cut 545)) (.cut 546)) (.split (.split (.cut 547) (.split (.split (.cut 548) (.cut 549)) (.cut 550))) (.cut 551))))))) (.cut 552)) (.split (.split (.cut 553) (.split (.split (.split (.cut 554) (.cut 555)) (.cut 556)) (.cut 557))) (.cut 558))) (.cut 559)) (.split (.split (.split (.split (.split (.split (.cut 560) (.split (.split (.split (.cut 561) (.split (.cut 562) (.split (.cut 563) (.split (.split (.cut 564) (.split (.cut 565) (.split (.split (.split (.cut 566) (.split (.cut 567) (.cut 568))) (.split (.cut 569) (.split (.split (.cut 570) (.split (.split (.cut 571) (.split (.cut 572) (.split (.cut 573) (.split (.cut 574) (.cut 575))))) (.cut 576))) (.cut 577)))) (.split (.split (.cut 578) (.split (.cut 579) (.cut 580))) (.cut 581))))) (.cut 582))))) (.cut 583)) (.cut 584))) (.split (.cut 585) (.split (.split (.split (.split (.split (.cut 586) (.split (.split (.cut 587) (.cut 588)) (.cut 589))) (.split (.cut 590) (.split (.split (.split (.split (.split (.cut 591) (.split (.cut 592) (.cut 593))) (.split (.cut 594) (.cut 595))) (.split (.split (.split (.split (.split (.cut 596) (.split (.cut 597) (.split (.split (.cut 598) (.split (.cut 599) (.split (.cut 600) (.split (.split (.cut 601) (.split (.cut 602) (.split (.cut 603) (.split (.cut 604) (.cut 605))))) (.cut 606))))) (.cut 607)))) (.cut 608)) (.cut 609)) (.split (.split (.split (.cut 610) (.split (.split (.split (.split (.cut 611) (.split (.split (.cut 612) (.cut 613)) (.cut 614))) (.split (.cut 615) (.split (.split (.split (.split (.split (.cut 616) (.split (.cut 617) (.split (.cut 618) (.split (.cut 619) (.split (.cut 620) (.cut 621)))))) (.split (.cut 622) (.cut 623))) (.split (.split (.cut 624) (.split (.split (.cut 625) (.cut 626)) (.split (.split (.cut 627) (.split (.cut 628) (.cut 629))) (.cut 630)))) (.split (.split (.split (.cut 631) (.cut 632)) (.split (.split (.split (.cut 633) (.cut 634)) (.cut 635)) (.cut 636))) (.split (.cut 637) (.split (.split (.split (.split (.split (.cut 638) (.cut 639)) (.cut 640)) (.cut 641)) (.cut 642)) (.cut 643)))))) (.cut 644)) (.split (.split (.cut 645) (.split (.cut 646) (.split (.cut 647) (.cut 648)))) (.cut 649))))) (.cut 650)) (.cut 651))) (.cut 652)) (.cut 653))) (.split (.split (.split (.split (.split (.split (.cut 654) (.cut 655)) (.split (.split (.cut 656) (.split (.split (.cut 657) (.split (.cut 658) (.cut 659))) (.cut 660))) (.cut 661))) (.cut 662)) (.cut 663)) (.cut 664)) (.split (.split (.split (.split (.split (.cut 665) (.cut 666)) (.cut 667)) (.cut 668)) (.cut 669)) (.cut 670))))) (.cut 671)) (.cut 672)))) (.cut 673)) (.cut 674)) (.split (.cut 675) (.cut 676))))) (.cut 677)) (.cut 678)) (.split (.split (.split (.split (.split (.cut 679) (.cut 680)) (.cut 681)) (.cut 682)) (.cut 683)) (.cut 684))) (.cut 685)))) (.cut 686)))) (.split (.split (.cut 687) (.split (.split (.split (.cut 688) (.cut 689)) (.cut 690)) (.cut 691))) (.cut 692))))) (.split (.cut 693) (.split (.cut 694) (.cut 695))))) (.cut 696))))))) (.cut 697))) (.cut 698))) (.cut 699)) (.split (.split (.split (.split (.split (.cut 700) (.cut 701)) (.split (.split (.cut 702) (.split (.split (.cut 703) (.split (.cut 704) (.split (.cut 705) (.split (.cut 706) (.split (.cut 707) (.split (.cut 708) (.cut 709))))))) (.cut 710))) (.split (.cut 711) (.split (.split (.split (.cut 712) (.split (.cut 713) (.split (.cut 714) (.cut 715)))) (.split (.split (.cut 716) (.split (.split (.split (.cut 717) (.split (.cut 718) (.split (.cut 719) (.cut 720)))) (.split (.split (.cut 721) (.split (.cut 722) (.split (.cut 723) (.split (.cut 724) (.split (.cut 725) (.cut 726)))))) (.split (.cut 727) (.split (.split (.cut 728) (.cut 729)) (.split (.split (.split (.cut 730) (.cut 731)) (.cut 732)) (.split (.split (.cut 733) (.split (.cut 734) (.split (.cut 735) (.cut 736)))) (.cut 737))))))) (.split (.split (.cut 738) (.split (.cut 739) (.split (.cut 740) (.cut 741)))) (.split (.split (.cut 742) (.split (.split (.cut 743) (.split (.split (.split (.cut 744) (.cut 745)) (.cut 746)) (.split (.split (.split (.cut 747) (.cut 748)) (.split (.split (.cut 749) (.split (.cut 750) (.split (.cut 751) (.cut 752)))) (.split (.cut 753) (.split (.cut 754) (.split (.cut 755) (.cut 756)))))) (.cut 757)))) (.cut 758))) (.split (.cut 759) (.split (.split (.split (.split (.split (.split (.cut 760) (.cut 761)) (.split (.cut 762) (.split (.cut 763) (.split (.cut 764) (.split (.cut 765) (.cut 766)))))) (.cut 767)) (.cut 768)) (.split (.split (.split (.split (.split (.split (.cut 769) (.split (.cut 770) (.split (.cut 771) (.cut 772)))) (.cut 773)) (.cut 774)) (.split (.split (.split (.cut 775) (.split (.split (.split (.cut 776) (.split (.split (.cut 777) (.split (.cut 778) (.split (.cut 779) (.split (.split (.cut 780) (.split (.cut 781) (.split (.cut 782) (.split (.cut 783) (.split (.cut 784) (.split (.cut 785) (.split (.cut 786) (.cut 787)))))))) (.cut 788))))) (.cut 789))) (.split (.split (.split (.cut 790) (.split (.cut 791) (.cut 792))) (.cut 793)) (.split (.split (.cut 794) (.split (.split (.split (.split (.cut 795) (.split (.cut 796) (.cut 797))) (.cut 798)) (.split (.split (.cut 799) (.split (.split (.split (.cut 800) (.split (.cut 801) (.split (.cut 802) (.cut 803)))) (.split (.cut 804) (.split (.cut 805) (.split (.split (.split (.cut 806) (.split (.cut 807) (.cut 808))) (.cut 809)) (.cut 810))))) (.cut 811))) (.split (.cut 812) (.split (.cut 813) (.cut 814))))) (.cut 815))) (.cut 816)))) (.split (.split (.cut 817) (.split (.split (.split (.cut 818) (.split (.cut 819) (.split (.split (.split (.cut 820) (.split (.cut 821) (.split (.cut 822) (.split (.split (.cut 823) (.split (.split (.split (.split (.cut 824) (.split (.cut 825) (.cut 826))) (.split (.cut 827) (.split (.cut 828) (.split (.cut 829) (.split (.split (.cut 830) (.split (.cut 831) (.split (.cut 832) (.split (.split (.cut 833) (.split (.cut 834) (.cut 835))) (.cut 836))))) (.cut 837)))))) (.cut 838)) (.split (.split (.cut 839) (.cut 840)) (.cut 841)))) (.cut 842))))) (.cut 843)) (.cut 844)))) (.cut 845)) (.cut 846))) (.split (.split (.split (.split (.cut 847) (.cut 848)) (.cut 849)) (.cut 850)) (.split (.split (.split (.split (.split (.split (.split (.split (.cut 851) (.cut 852)) (.cut 853)) (.cut 854)) (.cut 855)) (.split (.split (.split (.split (.split (.cut 856) (.split (.split (.split (.cut 857) (.split (.split (.cut 858) (.split (.cut 859) (.cut 860))) (.cut 861))) (.cut 862)) (.cut 863))) (.split (.cut 864) (.split (.split (.split (.split (.split (.split (.split (.cut 865) (.split (.cut 866) (.split (.cut 867) (.split (.split (.cut 868) (.split (.cut 869) (.split (.cut 870) (.split (.cut 871) (.cut 872))))) (.cut 873))))) (.cut 874)) (.split (.split (.split (.cut 875) (.split (.split (.cut 876) (.split (.cut 877) (.cut 878))) (.cut 879))) (.split (.cut 880) (.split (.split (.split (.split (.cut 881) (.split (.split (.cut 882) (.split (.cut 883) (.split (.split (.cut 884) (.split (.split (.cut 885) (.cut 886)) (.cut 887))) (.split (.cut 888) (.cut 889))))) (.cut 890))) (.split (.cut 891) (.split (.split (.split (.split (.split (.cut 892) (.split (.cut 893) (.cut 894))) (.split (.cut 895) (.cut 896))) (.split (.cut 897) (.split (.cut 898) (.cut 899)))) (.split (.split (.split (.cut 900) (.split (.split (.split (.cut 901) (.split (.cut 902) (.cut 903))) (.cut 904)) (.cut 905))) (.split (.split (.split (.cut 906) (.split (.cut 907) (.cut 908))) (.cut 909)) (.split (.split (.cut 910) (.cut 911)) (.cut 912)))) (.cut 913))) (.cut 914)))) (.cut 915)) (.cut 916)))) (.cut 917))) (.split (.split (.split (.cut 918) (.split (.split (.cut 919) (.split (.split (.cut 920) (.split (.split (.cut 921) (.cut 922)) (.cut 923))) (.cut 924))) (.cut 925))) (.cut 926)) (.split (.cut 927) (.cut 928)))) (.cut 929)) (.cut 930)) (.cut 931)))) (.cut 932)) (.cut 933)) (.cut 934))) (.cut 935)) (.cut 936)) (.cut 937)))))) (.split (.cut 938) (.split (.split (.split (.split (.split (.cut 939) (.split (.cut 940) (.cut 941))) (.cut 942)) (.cut 943)) (.cut 944)) (.split (.cut 945) (.cut 946))))) (.cut 947))) (.split (.cut 948) (.cut 949))) (.cut 950))) (.cut 951))))))) (.cut 952))) (.cut 953))))) (.cut 954)) (.split (.split (.split (.split (.cut 955) (.split (.cut 956) (.split (.split (.split (.cut 957) (.split (.split (.split (.split (.cut 958) (.split (.cut 959) (.split (.split (.split (.cut 960) (.cut 961)) (.cut 962)) (.cut 963)))) (.cut 964)) (.cut 965)) (.cut 966))) (.cut 967)) (.cut 968)))) (.cut 969)) (.split (.split (.split (.cut 970) (.cut 971)) (.cut 972)) (.split (.split (.split (.cut 973) (.split (.split (.split (.split (.cut 974) (.split (.cut 975) (.split (.split (.split (.cut 976) (.split (.cut 977) (.cut 978))) (.cut 979)) (.cut 980)))) (.cut 981)) (.cut 982)) (.cut 983))) (.cut 984)) (.cut 985)))) (.cut 986))) (.cut 987)))

set_option maxRecDepth 32000 in
private theorem root11 : table.Covers (root 1) (root 1) :=
  layout11.covers (groups := groups) (by decide +kernel)

private def layout12 : Layout := (.split (.split (.split (.split (.split (.cut 988) (.split (.split (.split (.split (.cut 989) (.split (.cut 990) (.split (.split (.cut 991) (.cut 992)) (.cut 993)))) (.cut 994)) (.cut 995)) (.cut 996))) (.cut 997)) (.cut 998)) (.cut 999)) (.split (.split (.split (.split (.split (.split (.split (.split (.cut 1000) (.cut 1001)) (.cut 1002)) (.cut 1003)) (.split (.split (.split (.split (.split (.split (.split (.split (.cut 1004) (.split (.split (.cut 1005) (.split (.cut 1006) (.split (.cut 1007) (.cut 1008)))) (.cut 1009))) (.cut 1010)) (.split (.split (.cut 1011) (.cut 1012)) (.cut 1013))) (.split (.cut 1014) (.split (.split (.cut 1015) (.split (.split (.split (.cut 1016) (.split (.cut 1017) (.cut 1018))) (.cut 1019)) (.split (.cut 1020) (.split (.cut 1021) (.split (.cut 1022) (.split (.cut 1023) (.split (.split (.split (.cut 1024) (.split (.split (.split (.cut 1025) (.cut 1026)) (.cut 1027)) (.split (.split (.cut 1028) (.cut 1029)) (.split (.split (.cut 1030) (.split (.split (.split (.cut 1031) (.split (.cut 1032) (.split (.cut 1033) (.split (.split (.cut 1034) (.split (.cut 1035) (.split (.cut 1036) (.split (.cut 1037) (.cut 1038))))) (.cut 1039))))) (.cut 1040)) (.split (.split (.cut 1041) (.split (.cut 1042) (.split (.split (.split (.cut 1043) (.split (.cut 1044) (.split (.split (.cut 1045) (.split (.split (.cut 1046) (.split (.cut 1047) (.split (.cut 1048) (.split (.cut 1049) (.split (.split (.split (.split (.cut 1050) (.split (.cut 1051) (.split (.cut 1052) (.split (.split (.cut 1053) (.split (.cut 1054) (.split (.cut 1055) (.split (.cut 1056) (.cut 1057))))) (.cut 1058))))) (.cut 1059)) (.split (.split (.cut 1060) (.split (.cut 1061) (.split (.split (.cut 1062) (.split (.cut 1063) (.split (.cut 1064) (.split (.split (.split (.cut 1065) (.split (.split (.cut 1066) (.cut 1067)) (.cut 1068))) (.cut 1069)) (.cut 1070))))) (.cut 1071)))) (.cut 1072))) (.cut 1073)))))) (.split (.cut 1074) (.split (.split (.split (.cut 1075) (.cut 1076)) (.cut 1077)) (.split (.cut 1078) (.split (.split (.split (.split (.split (.split (.cut 1079) (.split (.cut 1080) (.split (.split (.split (.cut 1081) (.cut 1082)) (.cut 1083)) (.cut 1084)))) (.cut 1085)) (.cut 1086)) (.split (.split (.split (.cut 1087) (.split (.split (.cut 1088) (.split (.split (.cut 1089) (.split (.split (.split (.split (.cut 1090) (.cut 1091)) (.cut 1092)) (.cut 1093)) (.cut 1094))) (.cut 1095))) (.cut 1096))) (.cut 1097)) (.cut 1098))) (.cut 1099)) (.cut 1100))))))) (.cut 1101)))) (.cut 1102)) (.cut 1103)))) (.cut 1104)))) (.split (.cut 1105) (.split (.split (.split (.split (.cut 1106) (.split (.cut 1107) (.cut 1108))) (.cut 1109)) (.cut 1110)) (.split (.split (.split (.cut 1111) (.split (.split (.split (.split (.cut 1112) (.split (.split (.cut 1113) (.split (.split (.cut 1114) (.cut 1115)) (.cut 1116))) (.cut 1117))) (.cut 1118)) (.cut 1119)) (.cut 1120))) (.cut 1121)) (.cut 1122)))))))) (.cut 1123)) (.cut 1124)))))))) (.split (.cut 1125) (.split (.cut 1126) (.cut 1127)))))) (.split (.split (.split (.split (.split (.cut 1128) (.cut 1129)) (.cut 1130)) (.cut 1131)) (.cut 1132)) (.split (.cut 1133) (.split (.split (.split (.cut 1134) (.split (.split (.cut 1135) (.split (.split (.cut 1136) (.cut 1137)) (.cut 1138))) (.split (.cut 1139) (.split (.split (.cut 1140) (.split (.split (.split (.split (.cut 1141) (.split (.cut 1142) (.split (.cut 1143) (.split (.split (.cut 1144) (.split (.split (.cut 1145) (.cut 1146)) (.cut 1147))) (.cut 1148))))) (.cut 1149)) (.split (.split (.cut 1150) (.split (.cut 1151) (.split (.cut 1152) (.cut 1153)))) (.cut 1154))) (.cut 1155))) (.cut 1156))))) (.cut 1157)) (.split (.split (.cut 1158) (.split (.cut 1159) (.split (.split (.split (.cut 1160) (.split (.split (.cut 1161) (.cut 1162)) (.cut 1163))) (.cut 1164)) (.cut 1165)))) (.cut 1166)))))) (.split (.split (.cut 1167) (.cut 1168)) (.split (.split (.cut 1169) (.cut 1170)) (.split (.cut 1171) (.split (.split (.split (.cut 1172) (.split (.cut 1173) (.split (.cut 1174) (.split (.cut 1175) (.split (.cut 1176) (.split (.cut 1177) (.cut 1178))))))) (.cut 1179)) (.split (.split (.cut 1180) (.split (.cut 1181) (.split (.split (.cut 1182) (.split (.cut 1183) (.split (.split (.split (.cut 1184) (.split (.cut 1185) (.cut 1186))) (.split (.cut 1187) (.split (.cut 1188) (.split (.cut 1189) (.split (.cut 1190) (.split (.cut 1191) (.split (.cut 1192) (.split (.split (.cut 1193) (.cut 1194)) (.cut 1195))))))))) (.cut 1196)))) (.split (.cut 1197) (.split (.cut 1198) (.split (.split (.split (.cut 1199) (.split (.cut 1200) (.split (.cut 1201) (.split (.split (.cut 1202) (.cut 1203)) (.cut 1204))))) (.cut 1205)) (.cut 1206))))))) (.split (.cut 1207) (.split (.cut 1208) (.split (.split (.split (.cut 1209) (.split (.split (.cut 1210) (.split (.split (.cut 1211) (.split (.cut 1212) (.cut 1213))) (.cut 1214))) (.cut 1215))) (.cut 1216)) (.split (.split (.cut 1217) (.split (.split (.split (.split (.cut 1218) (.split (.split (.split (.split (.cut 1219) (.split (.cut 1220) (.split (.cut 1221) (.cut 1222)))) (.cut 1223)) (.cut 1224)) (.split (.split (.split (.split (.split (.split (.split (.cut 1225) (.cut 1226)) (.cut 1227)) (.cut 1228)) (.cut 1229)) (.split (.split (.split (.split (.split (.split (.split (.split (.cut 1230) (.cut 1231)) (.cut 1232)) (.split (.cut 1233) (.split (.split (.cut 1234) (.split (.split (.split (.cut 1235) (.cut 1236)) (.cut 1237)) (.split (.split (.cut 1238) (.split (.cut 1239) (.split (.split (.cut 1240) (.split (.cut 1241) (.cut 1242))) (.split (.cut 1243) (.split (.split (.split (.cut 1244) (.cut 1245)) (.cut 1246)) (.split (.split (.split (.cut 1247) (.split (.split (.cut 1248) (.split (.cut 1249) (.cut 1250))) (.cut 1251))) (.split (.cut 1252) (.split (.split (.cut 1253) (.split (.cut 1254) (.cut 1255))) (.cut 1256)))) (.cut 1257))))))) (.split (.cut 1258) (.split (.cut 1259) (.split (.cut 1260) (.split (.split (.split (.split (.cut 1261) (.split (.split (.cut 1262) (.split (.cut 1263) (.cut 1264))) (.cut 1265))) (.cut 1266)) (.split (.split (.cut 1267) (.split (.split (.split (.split (.split (.split (.cut 1268) (.split (.cut 1269) (.split (.cut 1270) (.split (.cut 1271) (.cut 1272))))) (.cut 1273)) (.cut 1274)) (.split (.split (.split (.split (.split (.split (.split (.cut 1275) (.split (.split (.cut 1276) (.cut 1277)) (.cut 1278))) (.cut 1279)) (.cut 1280)) (.cut 1281)) (.split (.split (.cut 1282) (.cut 1283)) (.cut 1284))) (.cut 1285)) (.split (.split (.cut 1286) (.cut 1287)) (.cut 1288)))) (.split (.split (.cut 1289) (.cut 1290)) (.cut 1291))) (.cut 1292))) (.cut 1293))) (.cut 1294)))))))) (.split (.cut 1295) (.split (.cut 1296) (.split (.split (.split (.cut 1297) (.cut 1298)) (.cut 1299)) (.cut 1300))))))) (.cut 1301)) (.cut 1302)) (.cut 1303)) (.split (.split (.split (.split (.split (.cut 1304) (.split (.split (.cut 1305) (.split (.split (.split (.cut 1306) (.split (.cut 1307) (.split (.split (.cut 1308) (.split (.cut 1309) (.cut 1310))) (.cut 1311)))) (.cut 1312)) (.cut 1313))) (.split (.cut 1314) (.split (.split (.cut 1315) (.cut 1316)) (.cut 1317))))) (.cut 1318)) (.cut 1319)) (.cut 1320)) (.cut 1321))) (.cut 1322))) (.cut 1323)) (.cut 1324)))) (.cut 1325)) (.cut 1326)) (.cut 1327))) (.cut 1328))))))))))) (.cut 1329)) (.split (.split (.split (.split (.split (.cut 1330) (.split (.cut 1331) (.cut 1332))) (.cut 1333)) (.split (.split (.cut 1334) (.split (.cut 1335) (.cut 1336))) (.cut 1337))) (.split (.cut 1338) (.split (.split (.cut 1339) (.split (.split (.split (.split (.cut 1340) (.cut 1341)) (.cut 1342)) (.cut 1343)) (.split (.split (.split (.split (.cut 1344) (.cut 1345)) (.split (.split (.cut 1346) (.split (.split (.split (.cut 1347) (.cut 1348)) (.cut 1349)) (.cut 1350))) (.cut 1351))) (.split (.cut 1352) (.cut 1353))) (.split (.split (.split (.cut 1354) (.split (.split (.cut 1355) (.cut 1356)) (.cut 1357))) (.split (.cut 1358) (.split (.split (.split (.split (.split (.split (.split (.split (.split (.split (.split (.cut 1359) (.cut 1360)) (.cut 1361)) (.cut 1362)) (.cut 1363)) (.cut 1364)) (.cut 1365)) (.cut 1366)) (.cut 1367)) (.cut 1368)) (.cut 1369)) (.cut 1370)))) (.cut 1371))))) (.split (.split (.cut 1372) (.split (.split (.split (.cut 1373) (.split (.cut 1374) (.split (.cut 1375) (.split (.cut 1376) (.split (.cut 1377) (.split (.cut 1378) (.cut 1379))))))) (.split (.cut 1380) (.split (.split (.cut 1381) (.split (.cut 1382) (.cut 1383))) (.split (.cut 1384) (.split (.split (.cut 1385) (.split (.split (.cut 1386) (.split (.split (.cut 1387) (.split (.cut 1388) (.split (.cut 1389) (.split (.cut 1390) (.cut 1391))))) (.split (.cut 1392) (.cut 1393)))) (.split (.cut 1394) (.split (.split (.cut 1395) (.cut 1396)) (.cut 1397))))) (.cut 1398)))))) (.split (.split (.cut 1399) (.split (.cut 1400) (.split (.split (.cut 1401) (.split (.cut 1402) (.split (.split (.split (.cut 1403) (.cut 1404)) (.cut 1405)) (.cut 1406)))) (.cut 1407)))) (.split (.cut 1408) (.split (.cut 1409) (.split (.split (.split (.cut 1410) (.split (.split (.split (.split (.cut 1411) (.split (.split (.split (.cut 1412) (.split (.split (.split (.split (.cut 1413) (.split (.split (.cut 1414) (.split (.cut 1415) (.split (.cut 1416) (.split (.cut 1417) (.split (.cut 1418) (.split (.cut 1419) (.split (.cut 1420) (.split (.cut 1421) (.split (.cut 1422) (.split (.split (.cut 1423) (.split (.cut 1424) (.split (.cut 1425) (.split (.split (.cut 1426) (.cut 1427)) (.cut 1428))))) (.cut 1429))))))))))) (.split (.cut 1430) (.split (.cut 1431) (.cut 1432))))) (.cut 1433)) (.split (.split (.cut 1434) (.split (.split (.split (.cut 1435) (.split (.cut 1436) (.split (.cut 1437) (.split (.split (.split (.cut 1438) (.split (.cut 1439) (.split (.cut 1440) (.cut 1441)))) (.cut 1442)) (.cut 1443))))) (.cut 1444)) (.split (.split (.cut 1445) (.split (.cut 1446) (.split (.split (.cut 1447) (.cut 1448)) (.cut 1449)))) (.cut 1450)))) (.cut 1451))) (.cut 1452))) (.cut 1453)) (.cut 1454))) (.split (.cut 1455) (.split (.split (.split (.split (.split (.split (.split (.split (.split (.cut 1456) (.split (.cut 1457) (.split (.split (.cut 1458) (.split (.cut 1459) (.split (.split (.split (.cut 1460) (.split (.cut 1461) (.split (.cut 1462) (.split (.split (.cut 1463) (.split (.cut 1464) (.split (.cut 1465) (.split (.cut 1466) (.cut 1467))))) (.cut 1468))))) (.cut 1469)) (.split (.split (.cut 1470) (.split (.cut 1471) (.split (.split (.split (.cut 1472) (.split (.cut 1473) (.split (.split (.split (.split (.cut 1474) (.cut 1475)) (.split (.split (.split (.cut 1476) (.split (.split (.cut 1477) (.cut 1478)) (.cut 1479))) (.cut 1480)) (.split (.split (.cut 1481) (.split (.split (.split (.split (.cut 1482) (.cut 1483)) (.cut 1484)) (.cut 1485)) (.cut 1486))) (.cut 1487)))) (.split (.split (.cut 1488) (.cut 1489)) (.cut 1490))) (.cut 1491)))) (.cut 1492)) (.cut 1493)))) (.cut 1494))))) (.cut 1495)))) (.cut 1496)) (.cut 1497)) (.cut 1498)) (.split (.split (.split (.split (.split (.cut 1499) (.split (.split (.cut 1500) (.split (.split (.split (.split (.cut 1501) (.split (.split (.cut 1502) (.split (.split (.cut 1503) (.split (.split (.cut 1504) (.split (.split (.cut 1505) (.cut 1506)) (.split (.cut 1507) (.cut 1508)))) (.cut 1509))) (.cut 1510))) (.cut 1511))) (.cut 1512)) (.cut 1513)) (.cut 1514))) (.cut 1515))) (.cut 1516)) (.cut 1517)) (.cut 1518)) (.cut 1519))) (.cut 1520)) (.cut 1521)) (.cut 1522)) (.cut 1523)))) (.cut 1524)) (.cut 1525))) (.cut 1526)) (.cut 1527))))))) (.split (.cut 1528) (.split (.split (.split (.split (.cut 1529) (.cut 1530)) (.cut 1531)) (.cut 1532)) (.cut 1533))))))) (.cut 1534)))) (.split (.split (.cut 1535) (.split (.split (.cut 1536) (.cut 1537)) (.cut 1538))) (.split (.split (.split (.split (.cut 1539) (.split (.cut 1540) (.split (.cut 1541) (.split (.split (.split (.cut 1542) (.cut 1543)) (.cut 1544)) (.cut 1545))))) (.cut 1546)) (.cut 1547)) (.split (.split (.split (.split (.cut 1548) (.split (.split (.cut 1549) (.split (.cut 1550) (.split (.cut 1551) (.split (.cut 1552) (.split (.cut 1553) (.split (.cut 1554) (.cut 1555))))))) (.cut 1556))) (.split (.split (.cut 1557) (.split (.split (.split (.cut 1558) (.cut 1559)) (.cut 1560)) (.cut 1561))) (.split (.split (.split (.split (.split (.cut 1562) (.split (.cut 1563) (.cut 1564))) (.split (.cut 1565) (.split (.split (.cut 1566) (.split (.split (.cut 1567) (.split (.cut 1568) (.cut 1569))) (.cut 1570))) (.split (.cut 1571) (.cut 1572))))) (.cut 1573)) (.split (.split (.cut 1574) (.split (.cut 1575) (.split (.split (.split (.split (.cut 1576) (.cut 1577)) (.cut 1578)) (.cut 1579)) (.cut 1580)))) (.cut 1581))) (.split (.cut 1582) (.cut 1583))))) (.split (.split (.split (.cut 1584) (.cut 1585)) (.split (.split (.split (.cut 1586) (.split (.cut 1587) (.split (.split (.cut 1588) (.cut 1589)) (.split (.split (.cut 1590) (.split (.split (.cut 1591) (.split (.cut 1592) (.cut 1593))) (.cut 1594))) (.split (.split (.split (.cut 1595) (.split (.cut 1596) (.cut 1597))) (.cut 1598)) (.split (.split (.cut 1599) (.split (.cut 1600) (.cut 1601))) (.cut 1602))))))) (.split (.split (.cut 1603) (.split (.split (.cut 1604) (.cut 1605)) (.split (.cut 1606) (.split (.cut 1607) (.split (.split (.cut 1608) (.split (.cut 1609) (.cut 1610))) (.cut 1611)))))) (.split (.split (.cut 1612) (.split (.cut 1613) (.cut 1614))) (.split (.split (.split (.split (.cut 1615) (.split (.cut 1616) (.cut 1617))) (.cut 1618)) (.split (.split (.split (.cut 1619) (.cut 1620)) (.split (.cut 1621) (.cut 1622))) (.cut 1623))) (.split (.split (.split (.split (.split (.cut 1624) (.split (.cut 1625) (.split (.cut 1626) (.split (.cut 1627) (.cut 1628))))) (.split (.split (.cut 1629) (.split (.cut 1630) (.split (.cut 1631) (.cut 1632)))) (.split (.split (.cut 1633) (.cut 1634)) (.split (.split (.cut 1635) (.split (.cut 1636) (.split (.split (.cut 1637) (.split (.split (.cut 1638) (.cut 1639)) (.cut 1640))) (.cut 1641)))) (.split (.split (.cut 1642) (.split (.split (.split (.cut 1643) (.cut 1644)) (.cut 1645)) (.cut 1646))) (.split (.cut 1647) (.split (.split (.split (.split (.cut 1648) (.cut 1649)) (.cut 1650)) (.cut 1651)) (.cut 1652)))))))) (.cut 1653)) (.cut 1654)) (.split (.split (.split (.split (.split (.split (.cut 1655) (.split (.cut 1656) (.split (.cut 1657) (.cut 1658)))) (.split (.cut 1659) (.split (.cut 1660) (.cut 1661)))) (.cut 1662)) (.split (.split (.split (.split (.split (.cut 1663) (.cut 1664)) (.split (.split (.cut 1665) (.split (.cut 1666) (.split (.split (.cut 1667) (.split (.cut 1668) (.split (.cut 1669) (.split (.split (.cut 1670) (.split (.cut 1671) (.split (.cut 1672) (.split (.cut 1673) (.split (.cut 1674) (.split (.cut 1675) (.cut 1676))))))) (.split (.cut 1677) (.cut 1678)))))) (.cut 1679)))) (.split (.cut 1680) (.split (.cut 1681) (.split (.split (.split (.cut 1682) (.split (.cut 1683) (.split (.split (.split (.cut 1684) (.split (.cut 1685) (.split (.cut 1686) (.split (.split (.split (.cut 1687) (.cut 1688)) (.cut 1689)) (.cut 1690))))) (.cut 1691)) (.cut 1692)))) (.cut 1693)) (.cut 1694)))))) (.split (.split (.split (.cut 1695) (.split (.split (.cut 1696) (.split (.cut 1697) (.split (.cut 1698) (.split (.split (.cut 1699) (.split (.cut 1700) (.split (.cut 1701) (.cut 1702)))) (.cut 1703))))) (.cut 1704))) (.split (.cut 1705) (.split (.split (.cut 1706) (.split (.split (.cut 1707) (.split (.split (.cut 1708) (.split (.split (.cut 1709) (.cut 1710)) (.cut 1711))) (.cut 1712))) (.cut 1713))) (.cut 1714)))) (.split (.split (.cut 1715) (.split (.split (.split (.cut 1716) (.split (.cut 1717) (.split (.split (.split (.split (.cut 1718) (.split (.split (.cut 1719) (.split (.cut 1720) (.split (.cut 1721) (.split (.split (.cut 1722) (.cut 1723)) (.cut 1724))))) (.cut 1725))) (.split (.cut 1726) (.split (.split (.split (.cut 1727) (.split (.cut 1728) (.cut 1729))) (.split (.split (.cut 1730) (.split (.split (.cut 1731) (.split (.cut 1732) (.split (.split (.split (.cut 1733) (.split (.cut 1734) (.cut 1735))) (.cut 1736)) (.cut 1737)))) (.cut 1738))) (.split (.split (.split (.cut 1739) (.split (.cut 1740) (.split (.cut 1741) (.split (.split (.split (.cut 1742) (.split (.cut 1743) (.split (.cut 1744) (.split (.cut 1745) (.cut 1746))))) (.split (.split (.cut 1747) (.split (.cut 1748) (.cut 1749))) (.split (.cut 1750) (.split (.split (.split (.cut 1751) (.cut 1752)) (.split (.cut 1753) (.split (.cut 1754) (.split (.cut 1755) (.split (.split (.cut 1756) (.cut 1757)) (.cut 1758)))))) (.split (.split (.cut 1759) (.split (.cut 1760) (.split (.split (.cut 1761) (.split (.cut 1762) (.cut 1763))) (.cut 1764)))) (.split (.cut 1765) (.cut 1766))))))) (.cut 1767))))) (.cut 1768)) (.split (.split (.split (.cut 1769) (.cut 1770)) (.split (.split (.split (.split (.cut 1771) (.split (.cut 1772) (.split (.split (.cut 1773) (.cut 1774)) (.cut 1775)))) (.cut 1776)) (.cut 1777)) (.split (.split (.split (.split (.cut 1778) (.cut 1779)) (.split (.split (.split (.cut 1780) (.split (.cut 1781) (.cut 1782))) (.cut 1783)) (.cut 1784))) (.cut 1785)) (.cut 1786)))) (.cut 1787))))) (.cut 1788)))) (.cut 1789)) (.cut 1790)))) (.cut 1791)) (.cut 1792))) (.split (.cut 1793) (.split (.split (.split (.split (.cut 1794) (.split (.split (.split (.split (.split (.split (.cut 1795) (.cut 1796)) (.cut 1797)) (.split (.split (.split (.split (.cut 1798) (.cut 1799)) (.cut 1800)) (.split (.split (.split (.split (.split (.split (.cut 1801) (.split (.cut 1802) (.cut 1803))) (.cut 1804)) (.split (.split (.cut 1805) (.split (.split (.split (.split (.cut 1806) (.split (.cut 1807) (.split (.cut 1808) (.split (.cut 1809) (.cut 1810))))) (.cut 1811)) (.split (.split (.split (.cut 1812) (.split (.cut 1813) (.cut 1814))) (.split (.split (.split (.split (.cut 1815) (.split (.cut 1816) (.split (.cut 1817) (.split (.cut 1818) (.cut 1819))))) (.split (.cut 1820) (.cut 1821))) (.split (.split (.cut 1822) (.cut 1823)) (.cut 1824))) (.split (.split (.split (.split (.split (.cut 1825) (.split (.cut 1826) (.split (.cut 1827) (.cut 1828)))) (.cut 1829)) (.split (.split (.cut 1830) (.split (.cut 1831) (.cut 1832))) (.cut 1833))) (.split (.split (.split (.cut 1834) (.split (.split (.cut 1835) (.cut 1836)) (.cut 1837))) (.cut 1838)) (.cut 1839))) (.split (.cut 1840) (.cut 1841))))) (.cut 1842))) (.cut 1843))) (.cut 1844))) (.cut 1845)) (.cut 1846)) (.cut 1847))) (.cut 1848))) (.cut 1849)) (.cut 1850)) (.cut 1851))) (.cut 1852)) (.cut 1853)) (.cut 1854)))))) (.split (.split (.cut 1855) (.split (.split (.split (.cut 1856) (.split (.split (.split (.split (.cut 1857) (.split (.cut 1858) (.cut 1859))) (.cut 1860)) (.split (.split (.cut 1861) (.cut 1862)) (.cut 1863))) (.cut 1864))) (.cut 1865)) (.cut 1866))) (.split (.split (.split (.split (.split (.cut 1867) (.split (.cut 1868) (.cut 1869))) (.cut 1870)) (.cut 1871)) (.cut 1872)) (.split (.split (.split (.split (.split (.split (.split (.split (.split (.cut 1873) (.split (.split (.split (.cut 1874) (.cut 1875)) (.cut 1876)) (.cut 1877))) (.cut 1878)) (.cut 1879)) (.cut 1880)) (.split (.split (.split (.split (.split (.split (.split (.cut 1881) (.cut 1882)) (.cut 1883)) (.cut 1884)) (.cut 1885)) (.cut 1886)) (.cut 1887)) (.cut 1888))) (.cut 1889)) (.cut 1890)) (.cut 1891)) (.cut 1892))))) (.cut 1893))) (.cut 1894)) (.cut 1895))))))) (.split (.cut 1896) (.cut 1897)))) (.cut 1898))) (.cut 1899))))) (.cut 1900)) (.split (.split (.cut 1901) (.split (.cut 1902) (.cut 1903))) (.cut 1904))) (.cut 1905)))

set_option maxRecDepth 32000 in
private theorem root12 : table.Covers (root 1) (root 2) :=
  layout12.covers (groups := groups) (by decide +kernel)

private def layout22 : Layout := (.split (.split (.split (.cut 1906) (.cut 1907)) (.cut 1908)) (.cut 1909))

set_option maxRecDepth 32000 in
private theorem root22 : table.Covers (root 2) (root 2) :=
  layout22.covers (groups := groups) (by decide +kernel)

theorem all_pairs (a b : Fin 3) : table.Covers (root a) (root b) := by
  fin_cases a <;> fin_cases b
  · exact root00
  · exact root01
  · exact root02
  · exact table.covers_swap symmetric_pairs root01
  · exact root11
  · exact root12
  · exact table.covers_swap symmetric_pairs root02
  · exact table.covers_swap symmetric_pairs root12
  · exact root22

end LinePackings.NineHoleCover
